import CandidateI.DescentMeasure
import trust.OnePlaceInputs
import trust.CutLib

/-!
# Theorems 10.1 and 13.4 for every choice of the integral bases

In `CandidateI.BridgeDescent` a regular type refers to `ArticleI.chosenSeeds m`, one integral basis
of the space of the primitive characters of conductor `m`, fixed once for each `m`. The article
allows any basis with integer entries. A change of basis does not transfer Theorem 10.1, because its
band condition is imposed type by type.

`toSeedBasis` shows that every basis with integer entries has the properties recorded in the
structure `ArticleI.SeedBasis`, the only ones available for `chosenSeeds`. The `run_meta` block then
replaces the constant `chosenSeeds` by a variable `seeds : ∀ m [NeZero m], SeedBasis m` in every
definition, inductive type and theorem on which the statements depend, from the bottom upwards: a
declaration `u` that mentions it, directly or not, becomes `Abs.u seeds`. Every new declaration is
checked by the kernel, so no proof uses more about `chosenSeeds` than its type. The new statements
are the old ones with `chosenSeeds` replaced by `seeds`; the log prints them.

The versions with the suffix `_of_evertse` have the published input (a) as a hypothesis and reach
neither imported development.
-/

set_option autoImplicit false

open ArticleI Submodule
open scoped Classical

namespace CandidateTrust.DescentBases
noncomputable section

/-- Every `K`-basis with integer entries of the span of the primitive characters of conductor `m`,
as functions on the units, gives a `SeedBasis`. -/
def toSeedBasis (m : ℕ) [NeZero m] {I : Type} [Fintype I] (v : I → (ZMod m)ˣ → K)
    (independent : LinearIndependent K v)
    (integer : ∀ i u, ∃ z : ℤ, v i u = z)
    (spans : span K (Set.range v) = span K (primitiveColumns m)) : SeedBasis m where
  I := I
  finite := inferInstance
  v := v
  integral i := by
    refine ⟨?_, integer i⟩
    rw [← primitiveFibreSpace, ← spans]
    exact subset_span (Set.mem_range_self i)
  good k := by
    have e : span K (Set.range (periodicSeed m k ∘ v)) =
        span K {g | ∃ χ : DirichletCharacter K m, χ.IsPrimitive ∧ g = weighted χ k} := by
      rw [Set.range_comp, ← Submodule.map_span, spans, Submodule.map_span]
      congr 1
      ext y
      constructor
      · rintro ⟨u, ⟨χ, h, rfl⟩, rfl⟩
        exact ⟨χ, h, periodicCharacter χ k⟩
      rintro ⟨χ, h, rfl⟩
      exact ⟨_, ⟨χ, h, rfl⟩, periodicCharacter χ k⟩
    refine ⟨independent.map' _ (LinearMap.ker_eq_bot.mpr (periodicInj k)), fun i => ⟨?_, fun n => ?_⟩,
      e⟩
    · apply seedSpaceAllowed
      have sub : span K (Set.range (periodicSeed m k ∘ v)) ≤ seedSpace := by
        rw [e]
        apply span_le.mpr
        rintro _ ⟨χ, _, rfl⟩
        exact weightedMem χ k
      exact sub (subset_span (Set.mem_range_self i))
    rw [periodicCoeff, zeroExtension]
    split
    · exact ⟨0, by simp⟩
    split
    next h =>
      obtain ⟨z, hz⟩ := integer i h.unit
      exact ⟨(n : ℤ) ^ k * z, by simp [hz]⟩
    exact ⟨0, by simp⟩

end

open Lean Meta Elab Command CandidateTrust.CutLib

/-- The inductive type of a constructor or recursor; any other constant is itself. -/
def rep (env : Environment) (c : Name) : Name :=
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
  return (cs.map (rep env)).filter (· != c)

/-- Replace the constant `c` by `s`, and every constant `d` with `dirty d` by `pre ++ d` applied to
`s`, also in projections. -/
partial def substitute (c : Name) (s : Expr) (dirty : Name → Bool) (pre : Name) (e : Expr) : Expr :=
  e.replace fun
    | .const d ls =>
      if d == c then some s else if dirty d then some (.app (.const (pre ++ d) ls) s) else none
    | .proj S i b => if dirty S then some (.proj (pre ++ S) i (substitute c s dirty pre b)) else none
    | _ => none

/-- Add `pre ++ u` for every `u` below `roots` that depends on `c`, with `c` as a new first
argument. Constants of the libraries and of the modules `skip` are not visited: they do not depend
on `c`. Returns the numbers of theorems, definitions and inductive types added. -/
def abstractData (c : Name) (pre : Name) (skip : List Name) (roots : Array Name) :
    MetaM (Nat × Nat × Nat) := do
  let env ← getEnv
  let some ci := env.find? c | throwError "missing {c}"
  unless ci.levelParams.isEmpty do throwError "{c} is universe polymorphic"
  let flags := libFlags env
  let outside (x : Name) : Bool := inLib flags env x || match moduleOf? env x with
    | some m => skip.any (·.isPrefixOf m)
    | none => false
  let mut seen : Std.HashMap Name (Array Name) := {}
  let mut order : Array Name := #[]
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while stack.size > 0 do
    let (x, done) := stack[stack.size - 1]!
    stack := stack.pop
    if done then order := order.push x
    else if seen.contains x then continue
    else if x == c || outside x then seen := seen.insert x #[]
    else
      let ds := before env x
      seen := seen.insert x ds
      stack := stack.push (x, true)
      for d in ds do
        unless seen.contains d do stack := stack.push (d, false)
  let mut dirty : Std.HashSet Name := {}
  for x in order do
    if (seen.getD x #[]).any fun d => d == c || dirty.contains d then dirty := dirty.insert x
  for r in roots do unless dirty.contains r do throwError "{r} does not depend on {c}"
  let marked := dirty
  let isDirty (d : Name) : Bool := marked.contains (rep env d)
  let mut counts := (0, 0, 0)
  for x in order do
    unless dirty.contains x do continue
    let some info := env.find? x | throwError "missing {x}"
    counts ← withLocalDeclD `seeds ci.type fun s => do
      let sub := substitute c s isDirty pre
      match info with
      | .inductInfo i =>
        unless i.all == [x] do throwError "{x} belongs to a mutual block"
        let ctors ← i.ctors.mapM fun k => do
          let some kc := env.find? k | throwError "missing {k}"
          pure { name := pre ++ k, type := ← mkForallFVars #[s] (sub kc.type) : Constructor }
        addDecl (.inductDecl i.levelParams (i.numParams + 1)
          [{ name := pre ++ x, type := ← mkForallFVars #[s] (sub i.type), ctors := ctors }] false)
        pure (counts.1, counts.2.1, counts.2.2 + 1)
      | .thmInfo i =>
        addVersion info (pre ++ x) (← mkForallFVars #[s] (sub i.type))
          (← mkLambdaFVars #[s] (sub i.value))
        pure (counts.1 + 1, counts.2.1, counts.2.2)
      | .defnInfo i =>
        addVersion info (pre ++ x) (← mkForallFVars #[s] (sub i.type))
          (← mkLambdaFVars #[s] (sub i.value))
        pure (counts.1, counts.2.1 + 1, counts.2.2)
      | _ => throwError "{x}: kind not treated"
  return counts

set_option maxHeartbeats 0 in
run_meta do
  let n ← abstractData ``ArticleI.chosenSeeds `CandidateTrust.DescentBases.Abs
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
    #[``CandidateI.BridgeDescent.bandIndependence_any, ``CandidateI.BridgeDescent.shortMeasure_any,
      ``CandidateI.BridgeDescent.shortMeasure_printed, ``CandidateI.BridgeDescent.summable_input,
      ``CandidateI.BridgeDescent.scalarcells_any, ``CandidateI.BridgeDescent.scalarcells_markOne_any,
      `CandidateTrust.OnePlaceInputs.bandIndependence_any_of_evertse,
      `CandidateTrust.OnePlaceInputs.shortMeasure_any_of_evertse,
      `CandidateTrust.OnePlaceInputs.shortMeasure_printed_of_evertse,
      `CandidateTrust.OnePlaceInputs.scalarcells_any_of_evertse,
      `CandidateTrust.OnePlaceInputs.scalarcells_markOne_any_of_evertse]
  logInfo m!"DESCENTBASES added {n.1} theorems, {n.2.1} definitions, {n.2.2} inductive types"

/-- **Theorem 10.1, independence, for every choice of the integral bases.** -/
theorem bandIndependence : type_of% @Abs.CandidateI.BridgeDescent.bandIndependence_any :=
  @Abs.CandidateI.BridgeDescent.bandIndependence_any
/-- **Theorem 10.1, measure, for every choice of the integral bases.** -/
theorem shortMeasure : type_of% @Abs.CandidateI.BridgeDescent.shortMeasure_any :=
  @Abs.CandidateI.BridgeDescent.shortMeasure_any
/-- **Theorem 10.1, measure with the displayed `C_D`, for every choice of the integral bases**, over
any set of at least two primes that contains `S`. -/
theorem shortMeasurePrinted : type_of% @Abs.CandidateI.BridgeDescent.shortMeasure_printed :=
  @Abs.CandidateI.BridgeDescent.shortMeasure_printed
/-- **The series of Theorems 10.1 and 13.4 converge absolutely** at every contracting place, for every
choice of the integral bases. -/
theorem summableInput : type_of% @Abs.CandidateI.BridgeDescent.summable_input :=
  @Abs.CandidateI.BridgeDescent.summable_input
/-- **Theorem 13.4, first assertion, for every choice of the integral bases.** -/
theorem scalarcells : type_of% @Abs.CandidateI.BridgeDescent.scalarcells_any :=
  @Abs.CandidateI.BridgeDescent.scalarcells_any
/-- **Theorem 13.4 under (PS) with `e = 1`, for every choice of the integral bases.** -/
theorem scalarcells_markOne : type_of% @Abs.CandidateI.BridgeDescent.scalarcells_markOne_any :=
  @Abs.CandidateI.BridgeDescent.scalarcells_markOne_any
/-- `bandIndependence`, CONDITIONAL on `EvertseInterface`. -/
theorem bandIndependence_of_evertse :
    type_of% @Abs.CandidateTrust.OnePlaceInputs.bandIndependence_any_of_evertse :=
  @Abs.CandidateTrust.OnePlaceInputs.bandIndependence_any_of_evertse
/-- `shortMeasure`, CONDITIONAL on `EvertseInterface`. -/
theorem shortMeasure_of_evertse :
    type_of% @Abs.CandidateTrust.OnePlaceInputs.shortMeasure_any_of_evertse :=
  @Abs.CandidateTrust.OnePlaceInputs.shortMeasure_any_of_evertse
/-- `shortMeasurePrinted`, CONDITIONAL on `EvertseInterface`. -/
theorem shortMeasurePrinted_of_evertse :
    type_of% @Abs.CandidateTrust.OnePlaceInputs.shortMeasure_printed_of_evertse :=
  @Abs.CandidateTrust.OnePlaceInputs.shortMeasure_printed_of_evertse
/-- `scalarcells`, CONDITIONAL on `EvertseInterface`. -/
theorem scalarcells_of_evertse :
    type_of% @Abs.CandidateTrust.OnePlaceInputs.scalarcells_any_of_evertse :=
  @Abs.CandidateTrust.OnePlaceInputs.scalarcells_any_of_evertse
/-- `scalarcells_markOne`, CONDITIONAL on `EvertseInterface`. -/
theorem scalarcells_markOne_of_evertse :
    type_of% @Abs.CandidateTrust.OnePlaceInputs.scalarcells_markOne_any_of_evertse :=
  @Abs.CandidateTrust.OnePlaceInputs.scalarcells_markOne_any_of_evertse

run_meta do
  let env ← getEnv
  let bad := (unionClosure env #[``bandIndependence, ``shortMeasure, ``shortMeasurePrinted,
    ``summableInput, ``shortMeasurePrinted_of_evertse, ``scalarcells,
    ``scalarcells_markOne, ``bandIndependence_of_evertse, ``shortMeasure_of_evertse,
    ``scalarcells_of_evertse, ``scalarcells_markOne_of_evertse]).contains ``ArticleI.chosenSeeds
  if bad then throwError "DESCENTBASES the fixed choice is still used"
  let size ← checkUnion #[``bandIndependence_of_evertse, ``shortMeasure_of_evertse,
      ``shortMeasurePrinted_of_evertse, ``summableInput,
      ``scalarcells_of_evertse, ``scalarcells_markOne_of_evertse]
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"DESCENTBASES free of the fixed choice; versions free of the provider and of Matveev (union {size}); standard axioms"

end CandidateTrust.DescentBases
