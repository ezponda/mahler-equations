import RayCoefficientField
import RayHomogenization
import Mathlib.Algebra.Polynomial.Eval.Subring

/-! A common polynomial denominator for the actual augmented
companion blocks, over the finite coefficient field. -/
namespace ArticleI.Manuscript

open Polynomial
open scoped BigOperators

set_option autoImplicit false

private theorem polynomial_over_intermediateField (L : IntermediateField ℚ K)
    (P : Polynomial K) (h : ∀ n, P.coeff n ∈ L) :
    ∃ Q : Polynomial L, Q.map L.subtype = P := by
  let η : L →+* K := L.subtype
  have mapped : P ∈ (Polynomial.mapRingHom η).range := by
    apply (Polynomial.mem_map_range η).2
    intro n
    exact ⟨(⟨P.coeff n, h n⟩ : L), rfl⟩
  exact mapped

/-- The polynomial matrix presents the actual homogeneous step at
every point of the open disc. Over the chosen finite field it is
regular at every point mapped into that disc. -/
theorem rayCompanionCommonDenominator {J : Type} [Fintype J] {q : ℕ} (hq : 2 ≤ q)
    (x R : J → Series) (A : Matrix J J K) (unit : Function.Bijective A.mulVec)
    (conv : ∀ j, Converges (x j)) (rat : ∀ j, rationalCoefficients (x j))
    (rhs : ∀ j, AllowedRHS (R j))
    (eqs : ∀ j, x j = R j + ∑ l, A j l • V q (x l)) (α : K) (inside : InDisc α) :
    ∃ (L : IntermediateField ℚ K) (_ : FiniteDimensional ℚ L) (β : L)
      (N : Matrix (Option J) (Option J) (Polynomial L)) (D : Polynomial L)
      (y : ℕ → J → ℂ) (r : ℕ → J → K),
      (β : K) = α ∧
      (∀ z : ℂ, ‖z‖ < 1 → D.eval₂ (embed.comp L.subtype) z ≠ 0) ∧
      (∀ t, Values x (α^(q^t)) (y t)) ∧
      (∀ t i, RegularValue (R i) (α^(q^t)) (r t i)) ∧
      (∀ t i j, (L.subtype
        ((N i j).eval (β^(q^t)) / D.eval (β^(q^t)))) =
        homogeneousRayMatrix A (r t) i j) ∧
      ∀ t (i : Option J), i.elim (1 : ℂ) (y t) =
        ∑ j : Option J, embed (homogeneousRayMatrix A (r t) i j) *
          j.elim (1 : ℂ) (y (t+1)) := by
  classical
  obtain ⟨L, finite, hα, hA, _, data⟩ := rayFiniteCoefficientField α x R A rat rhs
  obtain ⟨y, r, values, reg, _, step⟩ :=
    homogeneousRayValuesOnOrbit hq x R A unit conv rhs eqs α inside
  choose NK DK represents roots numField denField using data
  choose n hn using fun i => polynomial_over_intermediateField L (NK i) (numField i)
  choose d hd using fun i => polynomial_over_intermediateField L (DK i) (denField i)
  let β : L := ⟨α, hα⟩
  let η : L →+* K := L.subtype
  let D : Polynomial L := ∏ j : J, d j
  let N : Matrix (Option J) (Option J) (Polynomial L)
    | none, none => D
    | none, some _ => 0
    | some i, none => n i * ∏ j ∈ Finset.univ.erase i, d j
    | some i, some j => Polynomial.C ⟨A i j, hA i j⟩ * D
  have noPole (z : ℂ) (hz : ‖z‖ < 1) (j : J) : (d j).eval₂ (embed.comp η) z ≠ 0 := by
    rw [← Polynomial.eval₂_map, hd]
    intro zero
    obtain ⟨m, hm, unity⟩ := roots j z zero
    exact hz.ne (normUnity hm unity)
  have noPoleD (z : ℂ) (hz : ‖z‖ < 1) : D.eval₂ (embed.comp η) z ≠ 0 := by
    change (Polynomial.eval₂RingHom (embed.comp η) z) D ≠ 0
    rw [show D = ∏ j : J, d j from rfl, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => noPole z hz j
  have restricted (t : ℕ) : η (β^(q^t)) = α^(q^t) := by
    rw [map_pow]
    rfl
  have size (t : ℕ) : ‖embed (α^(q^t))‖ < 1 := by
    rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) inside.2 (pow_ne_zero _ (by omega))
  have evalD (t : ℕ) : D.eval (β^(q^t)) ≠ 0 := by
    intro zero
    apply noPoleD (embed (α^(q^t))) (size t)
    rw [← restricted t, ← RingHom.comp_apply, Polynomial.eval₂_hom, zero, map_zero]
  have evalNum (t : ℕ) (j : J) :
      η ((n j).eval (β^(q^t))) = (NK j).eval (α^(q^t)) := by
    rw [← Polynomial.eval_map_apply, hn, restricted]
  have evalDen (t : ℕ) (j : J) :
      η ((d j).eval (β^(q^t))) = (DK j).eval (α^(q^t)) := by
    rw [← Polynomial.eval_map_apply, hd, restricted]
  have forcing (t : ℕ) (j : J) :
      η ((n j).eval (β^(q^t)) / (d j).eval (β^(q^t))) = r t j := by
    have nz : (DK j).eval (α^(q^t)) ≠ 0 := by
      intro zero
      apply noPole (embed (α^(q^t))) (size t) j
      rw [← Polynomial.eval₂_map, hd, Polynomial.eval₂_hom, zero, map_zero]
    have repr : RegularValue (R j) (α^(q^t))
        ((NK j).eval (α^(q^t)) / (DK j).eval (α^(q^t))) :=
      ⟨NK j, DK j, represents j, nz, (div_mul_cancel₀ _ nz).symm⟩
    have sum := ((rhsConverges (rhs j)) _ (size t)).of_norm.hasSum
    rw [map_div₀, evalNum, evalDen]
    exact embed.injective ((regularSum repr sum).symm.trans (regularSum (reg t j) sum))
  have productEval (w : L) (i : J) :
      D.eval w = (d i).eval w * (∏ j ∈ Finset.univ.erase i, d j).eval w := by
    have eq : d i * (∏ j ∈ Finset.univ.erase i, d j) = D :=
      Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)
    rw [← Polynomial.eval_mul, eq]
  refine ⟨L, finite, β, N, D, y, r, rfl, noPoleD, values, reg, ?_, step⟩
  intro t i j
  cases i with
  | none =>
    cases j with
    | none => simp [N, homogeneousRayMatrix, evalD]
    | some j => simp [N, homogeneousRayMatrix]
  | some i =>
    cases j with
    | none =>
      change η ((n i * ∏ j ∈ Finset.univ.erase i, d j).eval (β^(q^t)) /
        D.eval (β^(q^t))) = r t i
      have nz : (∏ j ∈ Finset.univ.erase i, d j).eval (β^(q^t)) ≠ 0 := by
        intro zero
        exact evalD t (by rw [productEval _ i, zero, mul_zero])
      rw [Polynomial.eval_mul, productEval _ i, mul_div_mul_right _ _ nz, forcing]
    | some j =>
      change η ((Polynomial.C (⟨A i j, hA i j⟩ : L) * D).eval (β^(q^t)) /
        D.eval (β^(q^t))) = A i j
      rw [Polynomial.eval_mul, Polynomial.eval_C, mul_div_cancel_right₀ _ (evalD t)]
      rfl

end ArticleI.Manuscript
