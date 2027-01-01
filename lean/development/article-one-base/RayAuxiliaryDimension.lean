import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

/-! The finite-degree rank sandwich for the coefficient matrix of
§8.2. The upper bound restricts the codomain. The lower bound
restricts the domain to one fixed set of independent columns. -/
namespace ArticleI.Manuscript
open MvPolynomial Finset
open scoped BigOperators

set_option autoImplicit false

noncomputable abbrev RayDegreeSpace (Z K : Type) [CommSemiring K] (H : ℕ) :=
  restrictTotalDegree Z K H

noncomputable def rayBoundedCoefficientMatrix {K Z I J : Type} [Field K] [Fintype I]
    (B : Matrix J I (MvPolynomial Z K)) (c H : ℕ)
    (degree : ∀ j i, (B j i).totalDegree ≤ c) :
    (I → RayDegreeSpace Z K H) →ₗ[K] J → RayDegreeSpace Z K (H+c) where
  toFun p j := ⟨∑ i, B j i * (p i).val, by
    apply Submodule.sum_mem
    intro i _
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (degree j i) ((mem_restrictTotalDegree _ _ _).mp (p i).property)).trans_eq
        (Nat.add_comm c H))⟩
  map_add' p u := by
    funext j
    apply Subtype.ext
    change (∑ i, B j i * ((p i).val + (u i).val)) = _
    simp only [mul_add, Finset.sum_add_distrib, Pi.add_apply, Submodule.coe_add]
  map_smul' k p := by
    funext j
    apply Subtype.ext
    change (∑ i, B j i * (k • (p i).val)) = k • ∑ i, B j i * (p i).val
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]; ring

/-- An injective square restriction over the rational function field
is injective on the original polynomial-coefficient vectors. -/
private theorem rayBoundedSquare_injective {K Z J : Type} [Field K] [Fintype J]
    (B : Matrix J J (MvPolynomial Z K)) (c H : ℕ)
    (degree : ∀ j i, (B j i).totalDegree ≤ c)
    (pivot : Function.Injective
      (B.map (algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)))).mulVec) :
    Function.Injective (rayBoundedCoefficientMatrix B c H degree) := by
  intro p u eq
  let f := algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K))
  have read (j : J) : (∑ i, B j i * (p i).val) = ∑ i, B j i * (u i).val :=
    congrArg Subtype.val (congrFun eq j)
  have read' : (B.map f).mulVec (fun i => f (p i).val) =
      (B.map f).mulVec (fun i => f (u i).val) := by
    funext j
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul] using
      congrArg f (read j)
  have eqF := pivot read'
  funext i
  exact Subtype.ext (IsFractionRing.injective _ _ (congrFun eqF i))

private theorem rayBoundedSquare_range_le {K Z I J : Type} [Field K] [Fintype I] [Fintype J]
    (B : Matrix J I (MvPolynomial Z K)) (pick : J ↪ I) (c H : ℕ)
    (degree : ∀ j i, (B j i).totalDegree ≤ c) :
    (rayBoundedCoefficientMatrix (fun j i => B j (pick i)) c H (fun j i => degree j (pick i))).range ≤
      (rayBoundedCoefficientMatrix B c H degree).range := by
  classical
  rintro _ ⟨p, rfl⟩
  let extend (i : I) := if h : i ∈ Set.range pick then p (Classical.choose h) else 0
  have on (j : J) : extend (pick j) = p j := by
    have mem : pick j ∈ Set.range pick := ⟨j,rfl⟩
    simp only [extend, dif_pos mem]
    rw [show Classical.choose mem = j from pick.injective (Classical.choose_spec mem)]
  refine ⟨extend, ?_⟩
  funext j
  apply Subtype.ext
  change (∑ i, B j i * (extend i).val) = ∑ i, B j (pick i) * (p i).val
  have outside : ∀ i ∈ (Finset.univ : Finset I), i ∉ (Finset.univ.map pick) →
      B j i * (extend i).val = 0 := by
    intro i _ no
    have nr : i ∉ Set.range pick := by
      rintro ⟨u, rfl⟩
      exact no (Finset.mem_map.mpr ⟨u,Finset.mem_univ _,rfl⟩)
    simp only [extend, dif_neg nr, Submodule.coe_zero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map pick)) outside, Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [on i]

/-- The coefficient-matrix rank lies between r copies of the input
degree space and r copies of the output degree space. The same
pivots and the same degree loss apply at every cutoff H. -/
theorem rayBoundedCoefficientMatrix_rank {K Z I J : Type} [Field K] [Finite Z] [Fintype I] [Fintype J]
    (B : Matrix J I (MvPolynomial Z K)) (pick : J ↪ I) (c : ℕ)
    (degree : ∀ j i, (B j i).totalDegree ≤ c)
    (pivot : Function.Injective
      (Matrix.map (fun j i => B j (pick i))
        (algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)))).mulVec)
    (H : ℕ) :
    Fintype.card J * Module.finrank K (RayDegreeSpace Z K H) ≤
      Module.finrank K (rayBoundedCoefficientMatrix B c H degree).range ∧
    Module.finrank K (rayBoundedCoefficientMatrix B c H degree).range ≤
      Fintype.card J * Module.finrank K (RayDegreeSpace Z K (H+c)) := by
  let g := rayBoundedCoefficientMatrix (fun j i => B j (pick i)) c H (fun j i => degree j (pick i))
  have ginj : Function.Injective g := rayBoundedSquare_injective _ _ _ _ pivot
  have dim (n : ℕ) :
      Module.finrank K (J → RayDegreeSpace Z K n) = Fintype.card J * Module.finrank K (RayDegreeSpace Z K n) := by
    let _ : Module.Free K (RayDegreeSpace Z K n) :=
      Module.Free.of_basis (MvPolynomial.basisRestrictSupport K {a : Z →₀ ℕ | a.sum (fun _ e => e) ≤ n})
    rw [Module.finrank_pi_fintype]
    simp
  constructor
  · rw [← dim H, (LinearEquiv.ofInjective g ginj).finrank_eq]
    exact Submodule.finrank_mono (rayBoundedSquare_range_le B pick c H degree)
  · rw [← dim (H+c)]
    exact Submodule.finrank_le _

private theorem raySurjectiveMatrix_pivot {K I J : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix J I K) (full : Function.Surjective A.mulVec) :
    ∃ pick : J ↪ I, Function.Injective (Matrix.mulVec (fun j i => A j (pick i) : Matrix J J K)) := by
  let col (i : I) (j : J) := A j i
  have spans : Submodule.span K (Set.range col) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨v, rfl⟩ := full x
    have exp : A.mulVec v = ∑ i, v i • col i := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [exp]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i)))
  obtain ⟨B, inRange, _, li⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range col)
  have size : Module.finrank K (Submodule.span K (Set.range col)) = Fintype.card J := by
    rw [spans, finrank_top, Module.finrank_pi]
  let index : J ≃ Fin (Module.finrank K (Submodule.span K (Set.range col))) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, size])
  choose colIndex val using inRange
  have inj : Function.Injective colIndex := by
    intro a b eq
    apply li.injective
    rw [← val a, ← val b, eq]
  let pick : J ↪ I := ⟨fun j => colIndex (index j), inj.comp index.injective⟩
  refine ⟨pick, ?_⟩
  let v (i : J) : J → K := fun j => A j (pick i)
  have matchV : v = B ∘ index := funext fun i => val (index i)
  have independent : LinearIndependent K v := by rw [matchV]; exact li.comp _ index.injective
  let B : Matrix J J K := fun j i => v i j
  change Function.Injective B.mulVec
  have exp (x : J → K) : B.mulVec x = ∑ i, x i • v i := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, B]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  intro x y he
  rw [exp, exp] at he
  have zero := (Fintype.linearIndependent_iff.mp independent) (x-y)
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, he, sub_self])
  funext i
  exact sub_eq_zero.mp (zero i)

/-- A full-row-rank rational matrix yields once and for all a
polynomial matrix, an independent set of columns and a degree
allowance. This is the data for the exact degree sandwich. -/
theorem rayRationalCoefficientMatrix_prepare {K Z I J : Type} [Field K] [Fintype I] [Fintype J]
    (A : Matrix J I (FractionRing (MvPolynomial Z K))) (full : Function.Surjective A.mulVec) :
    ∃ (B : Matrix J I (MvPolynomial Z K)) (D : MvPolynomial Z K) (pick : J ↪ I) (c : ℕ),
      D ≠ 0 ∧ B.map (algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K))) =
        (algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)) D) • A ∧
      (∀ j i, (B j i).totalDegree ≤ c) ∧
      Function.Injective ((Matrix.map (fun j i => B j (pick i))
        (algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)))).mulVec) := by
  classical
  let R := MvPolynomial Z K
  let F := FractionRing R
  let f := algebraMap R F
  obtain ⟨pick, injective⟩ := raySurjectiveMatrix_pivot A full
  obtain ⟨D, denom⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun ij : J × I => A ij.1 ij.2)
  choose x eq using denom
  let B : Matrix J I R := fun j i => x (j,i)
  let c := (Finset.univ : Finset (J × I)).sup fun ij => (B ij.1 ij.2).totalDegree
  have nz : (D : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp D.property
  have scale (j i) : f (B j i) = f (D : R) * A j i := by
    change f (x (j,i)) = _
    have read := eq (j,i)
    change f (x (j,i)) = (D : R) • A j i at read
    simpa only [Algebra.smul_def] using read
  refine ⟨B, D, pick, c, nz, ?_, fun j i => Finset.le_sup (f := fun ij : J × I => (B ij.1 ij.2).totalDegree)
    (Finset.mem_univ (j,i)), ?_⟩
  · apply Matrix.ext
    exact scale
  · intro p v he
    apply injective
    funext j
    have read := congrFun he j
    change (∑ i, f (B j (pick i)) * p i) = ∑ i, f (B j (pick i)) * v i at read
    have fnz : f (D : R) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr nz
    simp only [scale, mul_assoc, ← Finset.mul_sum] at read
    exact mul_left_cancel₀ fnz read

/-- Once a surjective rational coefficient map is specified, one
degree allowance gives the two finite estimates at every cutoff.
The rationalized polynomial matrix differs from the original map
by a single nonzero polynomial scalar. -/
theorem rayRationalCoefficientMatrix_degreeRanks {K Z I J : Type} [Field K] [Finite Z]
    [Fintype I] [Fintype J] (A : Matrix J I (FractionRing (MvPolynomial Z K)))
    (full : Function.Surjective A.mulVec) :
    ∃ (B : Matrix J I (MvPolynomial Z K)) (D : MvPolynomial Z K) (c : ℕ)
      (degree : ∀ j i, (B j i).totalDegree ≤ c),
      D ≠ 0 ∧ B.map (algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K))) =
        (algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)) D) • A ∧
      ∀ H : ℕ,
        Fintype.card J * Module.finrank K (RayDegreeSpace Z K H) ≤
          Module.finrank K (rayBoundedCoefficientMatrix B c H degree).range ∧
        Module.finrank K (rayBoundedCoefficientMatrix B c H degree).range ≤
          Fintype.card J * Module.finrank K (RayDegreeSpace Z K (H+c)) := by
  obtain ⟨B, D, pick, c, dn, scale, degree, pivot⟩ := rayRationalCoefficientMatrix_prepare A full
  exact ⟨B, D, c, degree, dn, scale, rayBoundedCoefficientMatrix_rank B pick c degree pivot⟩

/-- Embed the bounded polynomial coefficients into the rational
coefficient vector space before imposing the orbit relations. -/
noncomputable def rayBoundedCoefficientEmbedding {K Z I : Type} [Field K] (H : ℕ) :
    (I → RayDegreeSpace Z K H) →ₗ[K] I → FractionRing (MvPolynomial Z K) where
  toFun p i := algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)) (p i).val
  map_add' p u := by funext i; exact map_add _ _ _
  map_smul' c p := by
    funext i
    change algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)) (c • (p i).val) =
      c • algebraMap (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)) (p i).val
    simp only [Algebra.smul_def, map_mul]
    rw [← IsScalarTower.algebraMap_apply K (MvPolynomial Z K) (FractionRing (MvPolynomial Z K)) c]

set_option maxHeartbeats 850000 in
/-- Exact finite-degree quotient estimates, with no choice of pivots
or denominators left as a hypothesis. This is the matrix form of the
degree count for the bounded relation ideal. -/
theorem rayBoundedOrbitRelations_degreeRanks {K Z I : Type} [Field K] [Finite Z] [Fintype I]
    (L : Submodule (FractionRing (MvPolynomial Z K)) (I → FractionRing (MvPolynomial Z K))) :
    let F := FractionRing (MvPolynomial Z K)
    let r := Module.finrank F ((I → F) ⧸ L)
    ∃ c : ℕ, ∀ H : ℕ,
      let bounded := (L.restrictScalars K).comap (rayBoundedCoefficientEmbedding H)
      r * Module.finrank K (RayDegreeSpace Z K H) ≤
        Module.finrank K ((I → RayDegreeSpace Z K H) ⧸ bounded) ∧
      Module.finrank K ((I → RayDegreeSpace Z K H) ⧸ bounded) ≤
        r * Module.finrank K (RayDegreeSpace Z K (H+c)) := by
  classical
  let R := MvPolynomial Z K
  let F := FractionRing R
  let f := algebraMap R F
  let J := Fin (Module.finrank F ((I → F) ⧸ L))
  let coord : ((I → F) ⧸ L) ≃ₗ[F] (J → F) := (Module.finBasis F _).equivFun
  let quotient : (I → F) →ₗ[F] J → F := coord.toLinearMap.comp L.mkQ
  let A : Matrix J I F := fun j i => quotient (Pi.single i (1 : F)) j
  have asMatrix (p : I → F) : A.mulVec p = quotient p := by
    have expand : (∑ i, p i • Pi.single i (1 : F)) = p := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ ne
        simp [Pi.single_eq_of_ne ne.symm]
      · simp
    have image := congrArg quotient expand
    rw [map_sum] at image
    funext j
    rw [← image]
    simp [Matrix.mulVec, dotProduct, A, map_smul, Finset.sum_apply, mul_comm]
  have onto : Function.Surjective A.mulVec := by
    intro w
    obtain ⟨z, rfl⟩ := coord.surjective w
    obtain ⟨v, rfl⟩ := L.mkQ_surjective z
    exact ⟨v, asMatrix v⟩
  obtain ⟨B, D, c, degree, dn, scale, ranks⟩ := rayRationalCoefficientMatrix_degreeRanks A onto
  refine ⟨c, fun H => ?_⟩
  let g := rayBoundedCoefficientMatrix B c H degree
  let bounded := (L.restrictScalars K).comap (rayBoundedCoefficientEmbedding H)
  have fD : f D ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr dn
  have ker : g.ker = bounded := by
    ext p
    have eval (j : J) : f ((g p j).val) = f D * quotient (rayBoundedCoefficientEmbedding H p) j := by
      have entry (i : I) : f (B j i) = f D * A j i := congrFun (congrFun scale j) i
      change f (∑ i, B j i * (p i).val) = _
      rw [← asMatrix, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, entry i]
      exact mul_assoc _ _ _
    change g p = 0 ↔ rayBoundedCoefficientEmbedding H p ∈ L
    rw [← Submodule.Quotient.mk_eq_zero L]
    have eq {v : I → F} : quotient v = 0 ↔ Submodule.Quotient.mk v = (0 : (I → F) ⧸ L) := by
      change coord (Submodule.Quotient.mk v) = 0 ↔ Submodule.Quotient.mk v = 0
      rw [← coord.map_zero]
      exact coord.injective.eq_iff
    rw [← eq]
    constructor
    · intro zero
      funext j
      have ev := eval j
      rw [zero] at ev
      exact (mul_eq_zero.mp (ev.symm.trans (map_zero f))).resolve_left fD
    · intro zero
      funext j
      apply Subtype.ext
      apply IsFractionRing.injective R F
      rw [eval, zero]
      simp
  have dim : Module.finrank K ((I → RayDegreeSpace Z K H) ⧸ bounded) = Module.finrank K g.range := by
    rw [← ker]
    exact g.quotKerEquivRange.finrank_eq
  change _ ≤ Module.finrank K ((I → RayDegreeSpace Z K H) ⧸ bounded) ∧
    Module.finrank K ((I → RayDegreeSpace Z K H) ⧸ bounded) ≤ _
  rw [dim]
  have card : Fintype.card J = Module.finrank F ((I → F) ⧸ L) := Fintype.card_fin _
  simpa only [card] using ranks H

end ArticleI.Manuscript
