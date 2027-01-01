import RayAuxiliaryCoefficientSums
import RayAuxiliaryTailComposition

/-! The Taylor estimate for the actual evaluated remainder. -/
namespace ArticleI.Manuscript

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem rayMvPolynomialSeries_tail {Y Z : Type} [Fintype Y] [Fintype Z]
    (G : MvPowerSeries Z (MvPolynomial Y K)) (D p : ℕ) {r : ℝ} (hr : 0 < r)
    (degree : ∀ a, (MvPowerSeries.coeff a G).totalDegree ≤ D)
    (zero : ∀ a, a.degree < p → MvPowerSeries.coeff a G = 0)
    (summable : ∀ u, Summable (fun a : Z →₀ ℕ =>
      ‖embed ((MvPowerSeries.coeff a G).coeff u)‖ * r^(∑ i, a i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Yval : Y → ℂ) (z : Z → ℂ) (s M : ℝ),
      0 ≤ s → s ≤ r → 1 ≤ M → (∀ i, ‖Yval i‖ ≤ M) → (∀ i, ‖z i‖ ≤ s) →
      ∀ value, HasSum (rayMvTerm (eval₂Hom embed Yval) z G) value →
        ‖value‖ ≤ (M^D * (s / r)^p) * C := by
  classical
  let L := {β : Y →₀ ℕ // β.degree ≤ D}
  have : Finite L := by
    let en (l : L) (i : Y) : Fin (D+1) :=
      ⟨l.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i l.val).trans l.property)⟩
    exact Finite.of_injective en (fun a b eq => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun eq i)))
  let : Fintype L := Fintype.ofFinite L
  let idx : (Z → ℕ) ≃ (Z →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let c (l : L) (a : Z → ℕ) := embed ((MvPowerSeries.coeff (idx a) G).coeff l.val)
  have idxRead (a : Z → ℕ) (i : Z) : idx a i = a i := by
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply a) i
  have within (l : L) : (∑ i, l.val i) ≤ D := by
    rw [← Finsupp.degree_eq_sum]
    exact l.property
  have zeros (l : L) (a : Z → ℕ) (lt : (∑ i, a i) < p) : c l a = 0 := by
    have low : (idx a).degree < p := by simpa [Finsupp.degree_eq_sum, idxRead] using lt
    simp [c, zero _ low]
  have sums (l : L) : Summable (fun a => ‖c l a‖ * r^(∑ i, a i)) := by
    have hs := idx.summable_iff.mpr (summable l.val)
    simpa only [Function.comp_def, idxRead, c] using hs
  let C := ∑ l : L, ∑' a, (‖c l a‖ * r^(∑ i, a i))
  refine ⟨C, Finset.sum_nonneg fun l _ => tsum_nonneg fun a =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _), ?_⟩
  intro Yval z s M hs sr large matrix orbit value original
  obtain ⟨v, hv, bound⟩ :=
    rayTaylorTail_matrixComposition c (fun l i => l.val i) D p within zeros hr hs sr large sums Yval z matrix orbit
  let word (l : L) := ∏ i, Yval i ^ l.val i
  have expansion (a : Z → ℕ) :
      rayMvTerm (eval₂Hom embed Yval) z G (idx a) =
        ∑ l : L, word l * (c l a * ∏ i, z i ^ a i) := by
    let Q := MvPowerSeries.coeff (idx a) G
    have inside (u : Y →₀ ℕ) (hu : u ∈ Q.support) : u.degree ≤ D :=
      (le_totalDegree hu).trans (degree (idx a))
    have eval : eval₂ embed Yval Q = ∑ l : L, word l * embed (Q.coeff l.val) := by
      conv_lhs => rw [Q.as_sum]
      rw [eval₂_sum]
      let W : Finset (Y →₀ ℕ) := Finset.univ.image (fun l : L => l.val)
      have support : Q.support ⊆ W := fun u hu =>
        Finset.mem_image.mpr ⟨⟨u, inside u hu⟩, Finset.mem_univ _, rfl⟩
      calc
        _ = ∑ u ∈ Q.support, (∏ i, Yval i ^ u i) * embed (Q.coeff u) := by
          apply Finset.sum_congr rfl
          intro u _
          rw [eval₂_monomial, Finsupp.prod_fintype _ _ (by simp), mul_comm]
        _ = ∑ u ∈ W, (∏ i, Yval i ^ u i) * embed (Q.coeff u) := by
          exact (Finset.sum_subset (f := fun u => (∏ i, Yval i ^ u i) * embed (Q.coeff u))
            support (fun u _ hu => by
            rw [notMem_support_iff.mp hu, map_zero, mul_zero]))
        _ = _ := by
          rw [Finset.sum_image (fun _ _ _ _ eq => Subtype.ext eq)]
    change eval₂ embed Yval Q * (∏ i, z i ^ idx a i) = _
    rw [eval, Finset.sum_mul]
    simp only [c, Q, idxRead, mul_assoc]
  have valueEq : value = ∑ l : L, word l * v l := by
    have h := idx.hasSum_iff.mpr original
    have hsum : HasSum (fun a => ∑ l : L, word l * (c l a * ∏ i, z i ^ a i))
        (∑ l : L, word l * v l) :=
      hasSum_sum fun l _ => (hv l).mul_left (word l)
    rw [show (rayMvTerm (eval₂Hom embed Yval) z G) ∘ idx = _ from funext expansion] at h
    exact h.unique hsum
  simpa only [valueEq] using bound

end ArticleI.Manuscript
