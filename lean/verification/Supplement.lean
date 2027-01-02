import Lean
import MahlerEquations.ArticleI.Supplement

/-!
# Audit of the supplement of Article I

This file reads the compiled project and prints one line for each declaration that it examines:

* `PUBLIC <name> | <axioms> | <published inputs> | <libraries>` for every theorem of `MahlerEquations/ArticleI/Supplement.lean`;

The three lists come from the graph of constants, not from the source text: a declaration uses what its statement, its proof, or anything that these use, directly or not, names.
*Published inputs* are the two results that Article I takes from the literature, and the words after an input say how the statement shows it: as an instance argument, as an ordinary
hypothesis, or as one side of an equivalence with its own class. *Libraries* are those of `third_party/`.

The file fails to compile if a declaration is missing; if one uses an axiom other than `propext`, `Classical.choice`, `Quot.sound`; or if a statement still
has a published input as an argument. The two proofs of the inputs are in the list: they show which library proves which input.
`scripts/verify.sh` compares the lines with `verification/Supplement.txt`. Whether a statement says what the article prints is not decided here.
-/

open Lean Elab Command

namespace ProjectAudit

/-- the files whose theorems are public -/
def publicModules : List Name := [`MahlerEquations.ArticleI.Supplement]

/-- first components of the module names that must not be loaded, and what they belong to -/
def forbidden : List (Name × String) := [(`OAI, "a library that only Article II uses"), (`CandidateII, "Article II")]

/-- the libraries of `third_party/`: first component of their module names, and their name here -/
def libraries : List (Name × String) :=
  [(`P, "subspace"), (`Q, "subspace"), (`Statements, "subspace"), (`Matveev, "Matveev"), (`OAI, "OpenAI")]

/-- the two published inputs of Article I: their name in the article, their statement, and the class whose only field is that statement -/
def inputs : List (String × Name × Name) :=
  [("(a)", `MahlerEquations.ArticleI.EvertseCorollary, `ExternalInput.Evertse),
   ("(b)", `MahlerEquations.ArticleI.LogarithmBound, `ExternalInput.Logarithms)]


/-- the declarations cited in the coverage table -/
def cited : Array Name := #[]


def used (c : ConstantInfo) : Array Name :=
  let t := c.type.getUsedConstants
  let t := match c.value? (allowOpaque := true) with | some v => t ++ v.getUsedConstants | none => t
  match c with
  | .inductInfo i => t ++ i.ctors.toArray
  | .ctorInfo i => t.push i.induct
  | .recInfo i => t ++ i.all.toArray
  | _ => t

/-- how the binders of a statement show an input -/
partial def shown (statement cls : Name) : Expr → Option String
  | .forallE _ d b bi =>
    if d.getAppFn.isConstOf cls && bi.isInstImplicit then some "as an instance argument"
    else if d.getAppFn.isConstOf statement then some "as a hypothesis"
    else shown statement cls b
  | .app (.app (.const ``Iff _) a) b =>
    if (a.isConstOf statement && b.isConstOf cls) then some "as one side of an equivalence" else none
  | _ => none

elab "#project_audit" : command => do
  let env ← getEnv
  let modules := env.header.moduleNames
  for m in modules do
    for (r, what) in forbidden do
      if m.getRoot == r then throwError "the module {m} is loaded: it belongs to {what}"
  let moduleOf := fun (n : Name) => (env.getModuleIdxFor? n).map fun i => modules[i.toNat]!
  -- every theorem of the public files
  let mut names : Array Name := #[]
  for (n, c) in env.constants.map₁.toList do
    if let .thmInfo _ := c then
      if let some m := moduleOf n then
        if publicModules.contains m && !n.isInternalDetail && !isPrivateName n then names := names.push n
  names := names.qsort fun a b => a.toString < b.toString
  for n in cited do unless env.contains n do throwError "{n} is cited in the coverage table and does not exist"
  -- their closure, with the reversed edges
  let mut todo := names ++ cited
  let mut seen : NameSet := {}
  let mut back : Std.HashMap Name (Array Name) := {}
  let mut axs : Array Name := #[]
  let mut ofLibrary : Std.HashMap String (Array Name) := {}
  while h : 0 < todo.size do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "missing constant {n}"
    if let .axiomInfo _ := c then axs := axs.push n
    if let some m := moduleOf n then
      if let some (_, l) := libraries.find? (·.1 == m.getRoot) then ofLibrary := ofLibrary.alter l fun a => some ((a.getD #[]).push n)
    for m in used c do
      back := back.alter m fun a => some ((a.getD #[]).push n)
      unless seen.contains m do todo := todo.push m
  -- everything that reaches one of the given constants
  let above := fun (start : Array Name) => Id.run do
    let mut r : NameSet := {}
    let mut stack := start
    while h : 0 < stack.size do
      let n := stack[stack.size - 1]
      stack := stack.pop
      if r.contains n then continue
      r := r.insert n
      for m in back.getD n #[] do
        unless r.contains m do stack := stack.push m
    return r
  let axiomSets := (axs.qsort Name.lt).map fun a => (a, above #[a])
  let inputSets := inputs.map fun (l, s, c) => (l, s, c, above #[s])
  let librarySets := ["subspace", "Matveev", "OpenAI"].map fun l => (l, above (ofLibrary.getD l #[]))
  let line := fun (n : Name) => do
    let some c := env.find? n | throwError "missing constant {n}"
    let as := axiomSets.filterMap fun (a, r) => if r.contains n then some a else none
    for a in as do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "{n} uses the axiom {a}"
    let mut ls : List String := []
    for (l, s, cls, r) in inputSets do
      if (shown s cls c.type).isSome then throwError "{n} still has input {l} as an argument"
      if r.contains n then ls := ls ++ [s!"{l} proved"]
    let libs := librarySets.filterMap fun (l, r) => if r.contains n then some l else none
    let show' := fun (x : List String) => if x.isEmpty then "none" else ", ".intercalate x
    let kind := match c with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | .inductInfo _ => "structure" | _ => "other"
    return (kind, s!"{show' (as.toList.map toString)} | {show' ls} | {show' libs}")
  for n in names do IO.println s!"PUBLIC {n} | {(← line n).2}"
  for n in cited do
    let (kind, l) ← line n
    IO.println s!"COVERED {n} | {kind} | {(moduleOf n).getD .anonymous} | {l}"
  IO.println s!"TOTAL {names.size} public theorems, {cited.size} declarations cited in the coverage table, {seen.size} constants in their closure"

end ProjectAudit

#project_audit
