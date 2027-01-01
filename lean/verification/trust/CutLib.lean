import Lean

/-!
# Cut transformations for the trust audit (meta code only)

This module contains no mathematics. It provides two transformations of declarations of the
environment, each producing new declarations that are checked by the kernel (`addDecl`).

* `abstractConst c pre order`: for every constant `u` of `order` (a list in dependency order,
  computed outside Lean from the constant graph) whose closure contains the constant `c` (a proof of a proposition `P` with no universe parameters), add
  `pre ++ u : ∀ h : P, type u` with value `fun h => value u`, where `c` is replaced by `h` and
  every such `v` by `(pre ++ v) h`. After it, no new declaration mentions `c`.
* `weakenAll qs E pats pre names`: for every lemma of `names` (in dependency order) with a binder
  whose type is one of the constants `qs`, try to add `pre ++ L`, the same lemma with that binder
  of type `E`. In its type and value, every occurrence recognised by a pattern (the use of the
  `qs`-hypothesis through an interface map) is replaced by the new variable, and every call of an
  already weakened lemma by a call of its weakened version. The attempt fails, and nothing is
  added, if the old variable still occurs afterwards. The result is kernel-checked.

Both are conservative: whatever they add is checked by the kernel, so a mistake in this file (or in
the order given to it) can only make a transformation fail, never produce an unsound declaration.
`checkUnion` then verifies, over the whole constant closure, that the conditional theorems reach
none of the forbidden constants or modules.
-/

open Lean Meta Elab Command

namespace CandidateTrust.CutLib

def libRoots : List Name := [`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq, `Plausible,
  `ProofWidgets, `ImportGraph, `LeanSearchClient, `Lake, `Cli]

def moduleOf? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

/-- `flags[i]` says whether module `i` of the environment belongs to a library (Mathlib, core, ...). -/
def libFlags (env : Environment) : Array Bool :=
  env.header.moduleNames.map fun m => libRoots.any (·.isPrefixOf m)

def inLib (flags : Array Bool) (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => flags[i.toNat]!
  | none => false

def inLibrary (env : Environment) (c : Name) : Bool :=
  match moduleOf? env c with
  | some m => libRoots.any (·.isPrefixOf m)
  | none => false

/-- Post-order of the non-library constants of the closure of `roots`. -/
def postOrder (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let mut state : NameSet := {}
  let mut order : Array Name := #[]
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while hs : stack.size > 0 do
    let (x, post) := stack[stack.size - 1]
    stack := stack.pop
    if post then
      order := order.push x
    else
      if state.contains x || inLibrary env x then continue
      state := state.insert x
      stack := stack.push (x, true)
      if let some info := env.find? x then
        for d in info.getUsedConstantsAsSet do
          unless state.contains d || inLibrary env d do
            stack := stack.push (d, false)
  return order

/-- Closure of `root` (all constants, libraries included). -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut pending := #[root]
  let mut visited : NameSet := {}
  while hs : pending.size > 0 do
    let next := pending[pending.size - 1]
    pending := pending.pop
    unless visited.contains next do
      visited := visited.insert next
      if let some info := env.find? next then
        for dep in info.getUsedConstantsAsSet do
          unless visited.contains dep do
            pending := pending.push dep
  return visited

/-- Add a new version of `info` with name `n`, type `ty` and value `val`. -/
def addVersion (info : ConstantInfo) (n : Name) (ty : Expr) (val : Expr) : MetaM Unit := do
  let decl : Declaration ← match info with
    | .thmInfo _ =>
      pure (.thmDecl { name := n, levelParams := info.levelParams, type := ty, value := val })
    | .defnInfo d =>
      pure (.defnDecl
        { name := n, levelParams := info.levelParams, type := ty, value := val,
          hints := d.hints, safety := d.safety })
    | .opaqueInfo o =>
      pure (.opaqueDecl
        { name := n, levelParams := info.levelParams, type := ty, value := val,
          isUnsafe := o.isUnsafe })
    | _ => throwError "CUTLIB cannot transform {info.name}: not a definition or theorem"
  addDecl decl
  match (← getEnv).find? n with
  | some (.thmInfo _) | some (.defnInfo _) | some (.opaqueInfo _) => pure ()
  | _ => throwError "CUTLIB {n} was not added as a definition or theorem"

/-- Abstract the constant `c`; returns the dirty constants in dependency order. -/
def abstractConst (c : Name) (pre : Name) (order : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some ci := env.find? c | throwError "CUTLIB missing {c}"
  unless ci.levelParams.isEmpty do throwError "CUTLIB {c} is universe polymorphic"
  let order := order.filter fun u => u != c
  -- dirty: closure meets `c`, computed along the post-order
  let mut dirty : NameSet := {}
  for u in order do
    let deps := (env.find? u).map (·.getUsedConstantsAsSet) |>.getD {}
    let mut hit := deps.contains c
    unless hit do
      for d in deps do
        if dirty.contains d then
          hit := true
          break
    if hit then
      dirty := dirty.insert u
  let dirtyOrd := order.filter dirty.contains
  for u in dirtyOrd do
    let t0 ← IO.monoMsNow
    let info ← getConstInfo u
    let some v := info.value? (allowOpaque := true)
      | throwError "CUTLIB dirty constant {u} has no value"
    let (ty, val) ← withLocalDeclD `h ci.type fun h => do
      let tr (e : Expr) : Expr := e.replace fun s => match s with
        | .const k ls =>
          if k == c then some h
          else if dirty.contains k then some (mkApp (.const (pre ++ k) ls) h) else none
        | _ => none
      return (← mkForallFVars #[h] (tr info.type), ← mkLambdaFVars #[h] (tr v))
    addVersion info (pre ++ u) ty val
    IO.eprintln s!"CUTLIB abstract {u}: {(← IO.monoMsNow) - t0} ms"
  return dirtyOrd

/-- Index of the first binder of `ty` whose type is one of the constants `qs`. -/
def binderIndex? (qs : List Name) (ty : Expr) : Option Nat := go ty 0 where
  go : Expr → Nat → Option Nat
  | .forallE _ d b _, i =>
    match d.consumeMData with
    | .const k [] => if qs.contains k then some i else go b (i + 1)
    | _ => go b (i + 1)
  | .mdata _ e, i => go e i
  | _, _ => none

/-- A pattern: an application `head a₁ … aₖ …` whose first `arity` arguments are recognised by
`fn x y #[a₁, …, a_arity]` (old variable `x`, new variable `y`) is replaced by the result applied
to the remaining arguments. -/
structure Pattern where
  head : Name
  arity : Nat
  fn : Expr → Expr → Array Expr → Option Expr

/-- `x` (a free variable) occurs in `e`; cached traversal (proof terms share subterms). -/
def hasFV (x : Expr) (e : Expr) : Bool :=
  (e.find? fun s => s.isFVar && s.fvarId! == x.fvarId!).isSome

/-- One rewriting step at the application `s`, if any. -/
def step (pats : List Pattern) (done : NameMap (Nat × Name)) (x y : Expr) (s : Expr) :
    Option Expr :=
  match s.getAppFn with
  | .const k ls =>
    let args := s.getAppArgs
    let byPattern := pats.findSome? fun p =>
      if p.head == k && p.arity ≤ args.size then
        (p.fn x y (args.extract 0 p.arity)).map fun r => mkAppN r (args.extract p.arity args.size)
      else none
    match byPattern with
    | some r => some r
    | none =>
      match done.find? k with
      | some (j, k') =>
        if hj : j < args.size then
          if hasFV x args[j] then some (mkAppN (.const k' ls) (args.set! j y)) else none
        else none
      | none => none
  | _ => none

/-- Rewrite `e`: applications recognised by `pats`, and calls `M a₀ … aⱼ …` of weakened lemmas
(`done : M ↦ (j, M')`) whose argument `aⱼ` mentions `x`, which become `M' a₀ … y …` (the other
arguments are then rewritten too). Cached on shared subterms. -/
def rewrite (pats : List Pattern) (done : NameMap (Nat × Name)) (x y : Expr) (e : Expr) :
    CoreM Expr :=
  Core.transform e (pre := fun s =>
    return match step pats done x y s with
      | some r => .visit r
      | none => .continue)

/-- Where `x` still occurs, for the failure report: the head of the innermost application with
`x` as a direct argument, or a description of the position. -/
def blame (x : Expr) (e : Expr) : MetaM String := do
  let hit := e.find? fun s => match s with
    | .app _ (.fvar id) => id == x.fvarId!
    | _ => false
  match hit with
  | some s =>
    match s.getAppFn with
    | .const k _ => return s!"argument of {k}"
    | .fvar id => return s!"argument of the local {((← getLCtx).find? id).map (·.userName)}"
    | .bvar _ => return "argument of a bound variable"
    | .lam .. => return "argument of a lambda"
    | f => return s!"argument of a {f.ctorName}"
  | none =>
    let applied := e.find? fun s => s.isApp && s.getAppFn == x
    if applied.isSome then return "applied directly (the full statement is used)"
    return "other position"

/-- Try to weaken lemma `L` at binder `i`. Returns `none` on success, or a failure message. -/
def weaken (eTy : Expr) (pats : List Pattern) (pre : Name) (done : NameMap (Nat × Name))
    (L : Name) (i : Nat) : MetaM (Option MessageData) := do
  let info ← getConstInfo L
  let some val := info.value? (allowOpaque := true) | return some m!"no value"
  forallBoundedTelescope info.type (some i) fun xs rest => do
    let .forallE bn qTy body bi := rest.consumeMData | return some m!"binder {i} not found"
    withLocalDecl bn bi qTy fun x => withLocalDecl bn bi eTy fun y => do
      let ty ← rewrite pats done x y (body.instantiate1 x)
      let v ← rewrite pats done x y (mkAppN val (xs.push x)).headBeta
      if hasFV x ty then
        return some m!"type keeps the hypothesis ({← blame x ty})"
      if hasFV x v then
        return some m!"value keeps the hypothesis: {← blame x v}"
      let ty' ← mkForallFVars (xs.push y) ty
      let v' ← mkLambdaFVars (xs.push y) v
      try
        addVersion info (pre ++ L) ty' v'
        return none
      catch ex => return some m!"kernel: {ex.toMessageData}"

/-- Weaken every lemma of the closure of `roots` that has a `qs`-binder, in dependency order.
Returns the map of weakened lemmas and the failures. -/
def weakenAll (qs : List Name) (eTy : Expr) (pats : List Pattern) (pre : Name)
    (order : Array Name) : MetaM (NameMap (Nat × Name) × Array (Name × MessageData)) := do
  let env ← getEnv
  let mut done : NameMap (Nat × Name) := {}
  let mut failed : Array (Name × MessageData) := #[]
  for L in order do
    let some info := env.find? L | continue
    match info with
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
      if let some i := binderIndex? qs info.type then
        let t0 ← IO.monoMsNow
        let r ← weaken eTy pats pre done L i
        IO.eprintln s!"CUTLIB weaken {L} at {i}: {if r.isNone then "ok" else "failed"} {(← IO.monoMsNow) - t0} ms"
        match r with
        | none => done := done.insert L (i, pre ++ L)
        | some msg => failed := failed.push (L, msg)
    | _ => pure ()
  return (done, failed)

/-- The non-library constants of the closure of `roots` (one traversal for all of them). -/
def unionClosure (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let flags := libFlags env
  let mut pending := roots
  let mut visited : NameSet := {}
  while hs : pending.size > 0 do
    let next := pending[pending.size - 1]
    pending := pending.pop
    unless visited.contains next || inLib flags env next do
      visited := visited.insert next
      if let some info := env.find? next then
        for dep in info.getUsedConstantsAsSet do
          unless visited.contains dep do
            pending := pending.push dep
  return visited

/-- Fails unless no constant of the closure of `names` is in `bad` or in a module with a prefix in
`badModules`, and every name of `names` uses only the standard axioms. Returns the closure size. -/
def checkUnion (names : Array Name) (bad : List Name) (badModules : List Name) : CoreM Nat := do
  let env ← getEnv
  let cl := unionClosure env names
  let hits := bad.filter cl.contains
  unless hits.isEmpty do throwError "CUTLIB the closure reaches {hits}"
  let mut modHits : Array (Name × Name) := #[]
  for c in cl do
    if let some m := moduleOf? env c then
      if badModules.any (·.isPrefixOf m) then modHits := modHits.push (c, m)
  unless modHits.isEmpty do throwError "CUTLIB the closure reaches {modHits.toList.take 5}"
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in names do
    let axs ← collectAxioms n
    let nonstd := axs.toList.filter fun a => !std.contains a
    unless nonstd.isEmpty do throwError "CUTLIB {n} uses the non-standard {nonstd}"
  return cl.size

end CandidateTrust.CutLib

/-- A theorem of this module, so that `#print axioms` has an object. -/
theorem CandidateTrust.CutLib.sanity : True := trivial
