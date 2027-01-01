import CandidateI.MovedPoints
import CandidateI.Orbits.RotDiffSeveral
import CandidateI.Orbits.Transport
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Corollary 16.9 of Article I (Joint transcendence at moved points), first assertion

Printed statement (label `movedjoint`): let `β`, `v` and `ℂ_v` be as in Corollary 16.8(1), and let continuous
automorphisms `σ_1, …, σ_m` of `ℂ_v` satisfy `σ_j(β) = η_j β` for distinct roots of unity `η_j ≠ 1` whose
orders are powers of the same `p ∈ S`. For `t` distinct pairs `(a_i, k_i)` with `a_i ≥ 1` the values
`(θ^{k_i} F_{a_i})(β)` have transcendence degree at least `mt/(m+1)` over `K`.

* `rank_count`: if the `m t` numbers `σ_j(y_i) - y_i` are algebraically independent over `ℚ`, some
  algebraically independent subset of the `y_i` has at least `mt/(m+1)` elements.
* `independent_differences`: Lemma 16.7 and Theorem A(1) give the algebraic independence of the values of all
  the rotated differences.
* `movedjoint`: the printed statement. `movedjoint_independent`: algebraic independence when `t < m + 1`.

The second assertion, at the 2-adic points, is in `CandidateI.Orbits.MovedTwoAdic`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset I4Contacto
open scoped Classical

namespace CandidateI.Orbits.MovedJoint
noncomputable section

/-! ### The count of transcendence degrees -/

section Count
variable {F : Type*} [Field F] [CharZero F]

/-- A homomorphism maps elements algebraic over `ℚ[B]` to elements algebraic over `ℚ[σ(B)]`. -/
theorem algebraic_image (σ : F →+* F) (B : Set F) {x : F} (h : IsAlgebraic (Algebra.adjoin ℚ B) x) :
    IsAlgebraic (Algebra.adjoin ℚ (σ '' B)) (σ x) := by
  let s : F →ₐ[ℚ] F := σ.toRatAlgHom
  have maps (b : Algebra.adjoin ℚ B) : s b ∈ Algebra.adjoin ℚ (σ '' B) := by
    have e : (Algebra.adjoin ℚ B).map s = Algebra.adjoin ℚ (σ '' B) := AlgHom.map_adjoin s B
    rw [← e]
    exact ⟨b, b.2, rfl⟩
  let f : Algebra.adjoin ℚ B →ₐ[ℚ] Algebra.adjoin ℚ (σ '' B) :=
    (s.comp (Algebra.adjoin ℚ B).val).codRestrict _ maps
  exact h.ringHom_of_comp_eq f σ
    (fun a b hab => Subtype.ext (σ.injective (congrArg Subtype.val hab))) (RingHom.ext fun _ => rfl)

/-- If the numbers `σ_j(y_i) - y_i` are algebraically independent over `ℚ`, an algebraically independent
subset `B` of the `y_i` satisfies `m t ≤ (m+1) |B|`. -/
theorem rank_count {ι J : Type*} [Fintype ι] [Fintype J] (y : ι → F) (σ : J → F →+* F)
    (ind : AlgebraicIndependent ℚ fun x : ι × J => σ x.2 (y x.1) - y x.1) :
    ∃ B : Set F, B ⊆ Set.range y ∧ AlgebraicIndepOn ℚ id B ∧
      Fintype.card J * Fintype.card ι ≤ (Fintype.card J + 1) * B.ncard := by
  let M := AlgebraicIndependent.matroid ℚ F
  obtain ⟨B, hB⟩ := M.exists_isBasis (Set.range y)
  have closure (s : Set F) (x : F) : x ∈ M.closure s ↔ IsAlgebraic (Algebra.adjoin ℚ s) x := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact Subalgebra.mem_algebraicClosure _ _
  have finB : B.Finite := (Set.finite_range y).subset hB.subset
  let T : Set F := B ∪ ⋃ j, σ j '' B
  have finT : T.Finite := finB.union (Set.finite_iUnion fun j => finB.image (σ j))
  have cardT : T.ncard ≤ (Fintype.card J + 1) * B.ncard := by
    have h1 : (⋃ j, σ j '' B).ncard ≤ ∑ _j : J, B.ncard :=
      (Set.ncard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum fun j _ => Set.ncard_image_le finB)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    calc T.ncard ≤ B.ncard + (⋃ j, σ j '' B).ncard := Set.ncard_union_le _ _
      _ ≤ B.ncard + Fintype.card J * B.ncard := Nat.add_le_add_left h1 _
      _ = (Fintype.card J + 1) * B.ncard := by ring
  have base (i : ι) : y i ∈ M.closure B := hB.subset_closure ⟨i, rfl⟩
  have inside : (Set.range fun x : ι × J => σ x.2 (y x.1) - y x.1) ⊆ M.closure T := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    have h1 : y i ∈ M.closure T := M.closure_subset_closure Set.subset_union_left (base i)
    have h2 : σ j (y i) ∈ M.closure T :=
      M.closure_subset_closure ((Set.subset_iUnion (fun j => σ j '' B) j).trans Set.subset_union_right)
        ((closure _ _).mpr (algebraic_image (σ j) B ((closure _ _).mp (base i))))
    exact (closure _ _).mpr (((closure _ _).mp h2).sub ((closure _ _).mp h1))
  have indep : M.Indep (Set.range fun x : ι × J => σ x.2 (y x.1) - y x.1) := ind.to_subtype_range
  have bound : (Set.range fun x : ι × J => σ x.2 (y x.1) - y x.1).encard ≤ T.encard :=
    (indep.encard_le_eRk_of_subset inside).trans ((M.eRk_closure_eq T).trans_le (M.eRk_le_encard T))
  have card : (Set.range fun x : ι × J => σ x.2 (y x.1) - y x.1).ncard =
      Fintype.card J * Fintype.card ι := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ ind.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]
  refine ⟨B, hB.subset, hB.indep, ?_⟩
  rw [← card]
  refine le_trans ?_ cardT
  rw [← finT.cast_ncard_eq, ← (Set.finite_range _).cast_ncard_eq] at bound
  exact_mod_cast bound

/-- If moreover `t < m + 1`, the `y_i` are algebraically independent. -/
theorem independent_of_count {ι J : Type*} [Fintype ι] [Fintype J] (y : ι → F) (σ : J → F →+* F)
    (ind : AlgebraicIndependent ℚ fun x : ι × J => σ x.2 (y x.1) - y x.1)
    (few : Fintype.card ι < Fintype.card J + 1) : AlgebraicIndependent ℚ y := by
  obtain ⟨B, sub, hB, le⟩ := rank_count y σ ind
  have finR := Set.finite_range y
  have range_le : (Set.range y).ncard ≤ Fintype.card ι := by
    rw [← Set.image_univ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_image_le Set.finite_univ
  have card : Fintype.card ι ≤ B.ncard := by
    by_contra! lt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt lt
    rw [hd] at le few
    nlinarith
  have eq : B = Set.range y := Set.eq_of_subset_of_ncard_le sub (range_le.trans card) finR
  have inj : Function.Injective y := by
    have h : (y '' Set.univ).ncard = (Set.univ : Set ι).ncard := by
      rw [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, ← eq]
      exact le_antisymm (eq ▸ range_le) card
    exact Set.injOn_univ.mp (Set.injOn_of_ncard_image_eq h Set.finite_univ)
  subst eq
  exact AlgebraicIndependent.of_subtype_range inj hB

end Count

/-! ### The values of the rotated differences -/

variable {S : Alphabet}

/-- The first step of the proofs of Corollaries 16.8 and 16.9: by Lemma 16.7 and Theorem A(1) the values of
the `D_{a_i,k_i,η_j}` at a contracting place are algebraically independent over `K`. -/
theorem independent_differences {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hpq : p ≠ q) {ι J : Type} [Fintype ι] [Fintype J]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (e : ℕ) (η : J → K) (hη : ∀ j, η j ^ (p.val ^ e) = 1) (hη1 : ∀ j, η j ≠ 1)
    (ηinj : Function.Injective η) (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    AlgebraicIndependent K (values51 φ α fun x : ι × J =>
      PowerSeries.rescale (η x.2) (euler (k x.1) (F x.1)) - euler (k x.1) (F x.1)) := by
  let _ := φ.toAlgebra
  have hA : ∀ i, AllowedRHS
      (applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i)) := by
    intro i
    rw [show applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i) =
      RotDiffTwo.geom from hF i]
    exact CandidateI.RotDiff.allowed_geom
  choose N hN1 hNp hN using fun x : ι × J =>
    CandidateI.RotDiff.rotdiff hs p (fun _ => 1) (a x.1) (k x.1) e (hη x.2) (hz x.1) (hA x.1)
  have hN0 (x : ι × J) : N x ≠ 0 := fun h => by
    have := hN1 x
    rw [h, map_zero] at this
    exact zero_ne_one this
  have hd : Module.finrank ℚ (Width.diffSpace N) ≤ 2 :=
    A1.twoVariables _ q r fun x m hm j hj => by
      rcases hS j with h | h | h
      · subst h
        exact absurd (hNp x m hm) hj
      · exact Or.inl h
      · exact Or.inr h
  have zero (x : ι × J) : PowerSeries.constantCoeff
      (PowerSeries.rescale (η x.2) (euler (k x.1) (F x.1)) - euler (k x.1) (F x.1)) = 0 :=
    (CandidateI.RotDiff.rotdiff_solution hs p (fun _ => 1) (a x.1) (k x.1) e (hη x.2) (hz x.1)
      (hA x.1)).2.1
  have loc := (A1.atPlace hs N hN0 zero hN hd v φ nz lt).1
  have hker := loc.1.2
  have li := RotDiff.rotdiff_two hs p q hpq (fun x : ι × J => a x.1) (fun x => k x.1) (fun x => ha x.1) e
    (fun x => η x.2) (fun x => hη x.2) (fun x => hη1 x.2)
    (fun x x' h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg (fun z => z.2.1) h
      have h3 := congrArg (fun z => z.2.2) h
      exact Prod.ext (hinj (Prod.ext h1 h2)) (ηinj h3))
    (fun x => F x.1) (fun x => hz x.1) fun x => hF x.1
  rw [Powers.span_generators_eq_bot α li] at hker
  exact algebraicIndependent_iff_ker_eq_bot.mpr hker

/-- The coefficients of `θ^k F_a` are rational. -/
theorem euler_rat (hs : PrimeSet S) (a k : ℕ) {F : Series} (hz : PowerSeries.constantCoeff F = 0)
    (hF : applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a) F = RotDiffTwo.geom) :
    ∃ b : ℕ → ℚ, ∀ n, PowerSeries.coeff n (euler k F) = (b n : K) := by
  choose b hb using MovedPoints.coeff_rat hs a hz hF
  refine ⟨fun n => (n : ℚ) ^ k * b n, fun n => ?_⟩
  rw [coeffEuler, eulerLet, ← hb n]
  push_cast
  rfl

/-- The differences `σ_j(y_i) - y_i`, `y_i = (θ^{k_i} F_{a_i})(β)`, are algebraically independent. -/
theorem independent_moved {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hpq : p ≠ q) {ι J : Type} [Fintype ι] [Fintype J]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (σ : J → I4Descenso.evaluationField v →+* I4Descenso.evaluationField v) (hσ : ∀ j, Continuous (σ j))
    {β : K} (nz : β ≠ 0) (lt : ‖φ β‖ < 1) (e : ℕ) (ξ : J → I4Descenso.evaluationField v)
    (hξ : ∀ j, ξ j ^ (p.val ^ e) = 1) (hξ1 : ∀ j, ξ j ≠ 1) (ξinj : Function.Injective ξ)
    (hσβ : ∀ j, σ j (φ β) = ξ j * φ β) :
    letI := φ.toAlgebra
    AlgebraicIndependent K fun x : ι × J =>
      σ x.2 (values51 φ β (fun i => euler (k i) (F i)) x.1) -
        values51 φ β (fun i => euler (k i) (F i)) x.1 := by
  let _ : CharZero (I4Descenso.evaluationField v) := charZero_of_injective_ringHom φ.injective
  have pos := pow_pos (hs _ p.property).pos e
  choose η hη read using fun j => Transport.exists_root φ pos (hξ j)
  have ind := independent_differences hs p q r hS hpq a k ha hinj F hz hF e η hη
    (fun j h => hξ1 j (by rw [← read, h, map_one]))
    (fun j j' h => ξinj (by rw [← read, ← read, h])) v φ nz lt
  have eq (x : ι × J) : values51 φ β (fun x : ι × J =>
      PowerSeries.rescale (η x.2) (euler (k x.1) (F x.1)) - euler (k x.1) (F x.1)) x =
      σ x.2 (values51 φ β (fun i => euler (k i) (F i)) x.1) -
        values51 φ β (fun i => euler (k i) (F i)) x.1 := by
    have hA : AllowedRHS
        (applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a x.1) (F x.1)) := by
      rw [show applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a x.1) (F x.1) =
        RotDiffTwo.geom from hF x.1]
      exact CandidateI.RotDiff.allowed_geom
    have sol := MovedPoints.solution_euler hs (fun _ => 1) (a x.1) (k x.1) (hz x.1) hA
    have hn : ‖φ (η x.2)‖ = 1 :=
      MovedPoints.norm_root pos (by rw [← map_pow, hη, map_one])
    have step := MovedPoints.values_rescale hs sol v φ lt hn
    have lt' : ‖φ (η x.2 * β)‖ < 1 := by rw [map_mul, norm_mul, hn, one_mul]; exact lt
    obtain ⟨b, hb⟩ := euler_rat hs (a x.1) (k x.1) (hz x.1) (hF x.1)
    have term (z : K) : placeTerm φ (φ z) (euler (k x.1) (F x.1)) =
        fun n => (b n : I4Descenso.evaluationField v) * φ z ^ n :=
      funext fun n => by rw [placeTerm, hb n, map_ratCast]
    have h := hasValues51 hs (fun _ : Unit => sol) φ lt ()
    have h' := hasValues51 hs (fun _ : Unit => sol) φ lt' ()
    rw [term] at h h'
    rw [map_mul] at h'
    have moved := Torsion.map_value (σ x.2) (hσ x.2) b (β := φ β) (ξ := φ (η x.2))
      (by rw [hσβ, read]) h h'
    exact step.trans (by rw [← moved]; rfl)
  exact (funext eq) ▸ ind

/-! ### Corollary 16.9 -/

/-- **Corollary 16.9** (Joint transcendence at moved points; label `movedjoint`), first assertion. Let
continuous ring endomorphisms `σ_j` (`j ∈ J`, `m = |J|`) of the evaluation field at a place satisfy
`σ_j(β) = ξ_j β`, with `0 < |β| < 1` and distinct `ξ_j ≠ 1`, `ξ_j^{p^e} = 1`, `p ∈ S`. For distinct pairs
`(a_i, k_i)`, `a_i ≥ 1` (`i ∈ ι`, `t = |ι|`), the transcendence degree `d` over `K` of the field generated by
the values `(θ^{k_i} F_{a_i})(β)` satisfies `m t ≤ (m + 1) d`.

Difference: endomorphisms include the printed automorphisms, `S` is any alphabet of two or three primes with
`p ≠ q`, and `v` is a place of any number field. -/
theorem movedjoint {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hpq : p ≠ q) {ι J : Type} [Fintype ι] [Fintype J]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (σ : J → I4Descenso.evaluationField v →+* I4Descenso.evaluationField v) (hσ : ∀ j, Continuous (σ j))
    {β : K} (nz : β ≠ 0) (lt : ‖φ β‖ < 1) (e : ℕ) (ξ : J → I4Descenso.evaluationField v)
    (hξ : ∀ j, ξ j ^ (p.val ^ e) = 1) (hξ1 : ∀ j, ξ j ≠ 1) (ξinj : Function.Injective ξ)
    (hσβ : ∀ j, σ j (φ β) = ξ j * φ β) :
    letI := φ.toAlgebra
    ((Fintype.card J * Fintype.card ι : ℕ) : Cardinal) ≤ ((Fintype.card J + 1 : ℕ) : Cardinal) *
      Algebra.trdeg K (IntermediateField.adjoin K
        (Set.range (values51 φ β fun i => euler (k i) (F i)))) := by
  let _ : CharZero (I4Descenso.evaluationField v) := charZero_of_injective_ringHom φ.injective
  let _ := φ.toAlgebra
  let _ : IsScalarTower ℚ K (I4Descenso.evaluationField v) := IsScalarTower.of_algebraMap_eq fun x =>
    (map_ratCast φ x).symm
  have ind := (independent_moved hs p q r hS hpq a k ha hinj F hz hF v φ σ hσ nz lt e ξ hξ hξ1 ξinj
    hσβ).restrictScalars (R := ℚ) (algebraMap ℚ K).injective
  set y := values51 φ β fun i => euler (k i) (F i) with hy
  obtain ⟨B, sub, hB, le⟩ := rank_count y σ ind
  let L := IntermediateField.adjoin K (Set.range y)
  have hBK : AlgebraicIndependent K (fun b : B => (b : I4Descenso.evaluationField v)) :=
    AlgebraicIndependent.extendScalars K hB
  let z : B → L := fun b => ⟨b, IntermediateField.subset_adjoin K _ (sub b.2)⟩
  have hz' : AlgebraicIndependent K z := (AlgHom.algebraicIndependent_iff L.val L.val.injective).mp hBK
  have rank : Cardinal.mk B ≤ Algebra.trdeg K L := hz'.cardinalMk_le_trdeg
  have finB : B.Finite := (Set.finite_range y).subset sub
  calc ((Fintype.card J * Fintype.card ι : ℕ) : Cardinal)
      ≤ (((Fintype.card J + 1) * B.ncard : ℕ) : Cardinal) := by exact_mod_cast le
    _ = ((Fintype.card J + 1 : ℕ) : Cardinal) * Cardinal.mk B := by
        rw [Nat.cast_mul, Set.cast_ncard finB]
    _ ≤ _ := mul_le_mul_right rank _

/-- In the situation of `movedjoint`, the values are algebraically independent over `K` when `t < m + 1`. -/
theorem movedjoint_independent {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hpq : p ≠ q) {ι J : Type} [Fintype ι] [Fintype J]
    (few : Fintype.card ι < Fintype.card J + 1)
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (σ : J → I4Descenso.evaluationField v →+* I4Descenso.evaluationField v) (hσ : ∀ j, Continuous (σ j))
    {β : K} (nz : β ≠ 0) (lt : ‖φ β‖ < 1) (e : ℕ) (ξ : J → I4Descenso.evaluationField v)
    (hξ : ∀ j, ξ j ^ (p.val ^ e) = 1) (hξ1 : ∀ j, ξ j ≠ 1) (ξinj : Function.Injective ξ)
    (hσβ : ∀ j, σ j (φ β) = ξ j * φ β) :
    letI := φ.toAlgebra
    AlgebraicIndependent K (values51 φ β fun i => euler (k i) (F i)) := by
  let _ : CharZero (I4Descenso.evaluationField v) := charZero_of_injective_ringHom φ.injective
  let _ := φ.toAlgebra
  let _ : IsScalarTower ℚ K (I4Descenso.evaluationField v) := IsScalarTower.of_algebraMap_eq fun x =>
    (map_ratCast φ x).symm
  have ind := (independent_moved hs p q r hS hpq a k ha hinj F hz hF v φ σ hσ nz lt e ξ hξ hξ1 ξinj
    hσβ).restrictScalars (R := ℚ) (algebraMap ℚ K).injective
  exact (independent_of_count _ σ ind few).extendScalars K

end
end CandidateI.Orbits.MovedJoint
