import Lean
import CandidateI.DescentMeasure

/-!
# Theorems 10.1 and 13.4 with the integral bases as a variable: generated declarations

In `CandidateI.BridgeDescent` and `CandidateI.DescentMeasure` a regular type refers to `ArticleI.chosenSeeds m`, one integral basis of the
space of the primitive characters of conductor `m`, fixed once for each `m`. The article allows any basis with integer entries. A
change of basis does not transfer Theorem 10.1, because its band condition is imposed type by type.

The command at the end of this file replaces the constant `chosenSeeds` by a variable `seeds : ∀ m [NeZero m], SeedBasis m` in every
definition, structure and theorem on which those statements depend, from the bottom upwards. A declaration `u` that mentions it,
directly or not, becomes `CandidateI.AnyBasis.Generated.u`, with `seeds` as a new first argument. Lean's kernel checks each new
declaration, as it checks any other. So a mistake in the code below can make it fail, but cannot give a wrong theorem, and no
proof uses more about `chosenSeeds` than its type.

The statements to read are in `CandidateI.AnyBasis.Descent`. They do not mention the generated names.
-/

set_option autoImplicit false

open Lean Meta Elab Command

namespace CandidateI.AnyBasis

/-- The libraries whose modules are not visited. -/
def libraryRoots : List Name := [`Mathlib, `Init, `Lean, `Std, `Batteries, `Aesop, `Qq, `Plausible,
  `ProofWidgets, `ImportGraph, `LeanSearchClient, `Lake, `Cli]

/-- `flags[i]` says whether module `i` of the environment belongs to a library. -/
def libraryFlags (env : Environment) : Array Bool :=
  env.header.moduleNames.map fun m => libraryRoots.any (·.isPrefixOf m)

/-- The constant `c` is declared in a library. -/
def inLibrary (flags : Array Bool) (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => flags[i.toNat]!
  | none => false

/-- Add a new version of `info` with name `n`, type `ty` and value `val`. -/
def addVersion (info : ConstantInfo) (n : Name) (ty val : Expr) : MetaM Unit := do
  match info with
  | .thmInfo _ =>
    addDecl (.thmDecl { name := n, levelParams := info.levelParams, type := ty, value := val })
  | .defnInfo d =>
    addDecl (.defnDecl { name := n, levelParams := info.levelParams, type := ty, value := val,
                         hints := d.hints, safety := d.safety })
  | _ => throwError "{info.name} is not a definition or a theorem"

/-- The inductive type of a constructor or recursor; any other constant is itself. -/
def representative (env : Environment) (c : Name) : Name :=
  match env.find? c with
  | some (.ctorInfo i) => i.induct
  | some (.recInfo i) => i.all.headD c
  | _ => c

/-- The constants that must exist before `c`; an inductive type counts with its constructors. -/
def before (env : Environment) (c : Name) : Array Name := Id.run do
  let cs := match env.find? c with
    | some (.inductInfo i) => i.ctors.foldl (fun acc k => match env.find? k with
        | some info => acc ++ info.type.getUsedConstants
        | none => acc) i.type.getUsedConstants
    | some info => info.getUsedConstantsAsSet.toArray
    | none => #[]
  return (cs.map (representative env)).filter (· != c)

/-- Replace the constant `c` by `s`, and every constant `d` with `dependent d` by `pre ++ d` applied to `s`, also in projections. -/
partial def substitute (c : Name) (s : Expr) (dependent : Name → Bool) (pre : Name) (e : Expr) : Expr :=
  e.replace fun
    | .const d ls =>
      if d == c then some s else if dependent d then some (.app (.const (pre ++ d) ls) s) else none
    | .proj S i b =>
      if dependent S then some (.proj (pre ++ S) i (substitute c s dependent pre b)) else none
    | _ => none

/-- Add `pre ++ u` for every `u` below `roots` that depends on the constant `c`, with `c` as a new first argument. Returns the
numbers of theorems, definitions and inductive types added. -/
def abstractConstant (c : Name) (pre : Name) (roots : Array Name) : MetaM (Nat × Nat × Nat) := do
  let env ← getEnv
  let some ci := env.find? c | throwError "missing constant {c}"
  unless ci.levelParams.isEmpty do throwError "{c} is universe polymorphic"
  let flags := libraryFlags env
  -- the constants below `roots`, each after those that it uses
  let mut seen : Std.HashMap Name (Array Name) := {}
  let mut order : Array Name := #[]
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while stack.size > 0 do
    let (x, done) := stack[stack.size - 1]!
    stack := stack.pop
    if done then order := order.push x
    else if seen.contains x then continue
    else if x == c || inLibrary flags env x then seen := seen.insert x #[]
    else
      let ds := before env x
      seen := seen.insert x ds
      stack := stack.push (x, true)
      for d in ds do
        unless seen.contains d do stack := stack.push (d, false)
  let mut dependent : Std.HashSet Name := {}
  for x in order do
    if (seen.getD x #[]).any fun d => d == c || dependent.contains d then dependent := dependent.insert x
  for r in roots do unless dependent.contains r do throwError "{r} does not depend on {c}"
  let marked := dependent
  let isDependent (d : Name) : Bool := marked.contains (representative env d)
  let mut counts := (0, 0, 0)
  for x in order do
    unless marked.contains x do continue
    let some info := env.find? x | throwError "missing constant {x}"
    counts ← withLocalDeclD `seeds ci.type fun s => do
      let sub := substitute c s isDependent pre
      match info with
      | .inductInfo i =>
        unless i.all == [x] do throwError "{x} belongs to a mutual block"
        let ctors ← i.ctors.mapM fun k => do
          let some kc := env.find? k | throwError "missing constant {k}"
          pure { name := pre ++ k, type := ← mkForallFVars #[s] (sub kc.type) : Constructor }
        addDecl (.inductDecl i.levelParams (i.numParams + 1)
          [{ name := pre ++ x, type := ← mkForallFVars #[s] (sub i.type), ctors := ctors }] false)
        pure (counts.1, counts.2.1, counts.2.2 + 1)
      | .thmInfo i =>
        addVersion info (pre ++ x) (← mkForallFVars #[s] (sub i.type)) (← mkLambdaFVars #[s] (sub i.value))
        pure (counts.1 + 1, counts.2.1, counts.2.2)
      | .defnInfo i =>
        addVersion info (pre ++ x) (← mkForallFVars #[s] (sub i.type)) (← mkLambdaFVars #[s] (sub i.value))
        pure (counts.1, counts.2.1 + 1, counts.2.2)
      | _ => throwError "{x}: kind of declaration not treated"
  return counts

end CandidateI.AnyBasis

set_option maxHeartbeats 0 in
run_meta do
  let n ← CandidateI.AnyBasis.abstractConstant ``ArticleI.chosenSeeds `CandidateI.AnyBasis.Generated
    #[``CandidateI.BridgeDescent.bandIndependence_any, ``CandidateI.BridgeDescent.shortMeasure_printed,
      ``CandidateI.BridgeDescent.summable_input, ``CandidateI.BridgeDescent.scalarcells_any,
      ``CandidateI.BridgeDescent.scalarcells_markOne_any]
  logInfo m!"{n.1} theorems, {n.2.1} definitions and {n.2.2} structures or inductive types added"
