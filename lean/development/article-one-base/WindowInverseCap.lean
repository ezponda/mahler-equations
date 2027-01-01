import WindowInverseSlot
import WindowAssignmentCosts
import WindowCappedConvolution

/-! The inverse construction has positive Taylor indices and respects
the actual cap on every fibre, including unused near positions. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

variable {S : Alphabet} {I : Type} [Fintype I] {J : ℕ} {a : I → S →₀ ℕ}
variable {L δ m C₁ : ℝ} {K : ℕ}

/-- The sum of the indicated near shifts fits below a regular target
on one common tail. All prime subsets and all bounded choices of
filter degrees are covered by this estimate. -/
theorem inverseWindowRoom (S : Alphabet) (δ ρ C₁ : ℝ) (cp : 0 < C₁)
    (margin : (((S.card-1:ℕ):ℝ)*δ) < ρ) (N B : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {I : Type} [Fintype I] {J : ℕ} {a : I → S →₀ ℕ}
      {m : ℝ} {K : ℕ}, TaggedCoverAt S J a L δ m C₁ K →
      ∀ (i : I) (u : ℕ) (T : Finset S) (e : S → ℕ),
      L ≤ (index S (a i) : ℝ) → L^ρ ≤ (u:ℝ) →
      T.card ≤ N → (∀ p ∈ T, 0 < a i p ∧ e p ≤ B) →
      ∑ p ∈ T, e p * nearWindowBox S (a i) p (windowPadding S L δ) < u*index S (a i) := by
  let E := (((S.card-1:ℕ):ℝ)*δ)
  filter_upwards [windowPowerMargin ((N:ℝ)*B*C₁) (1+E) (1+ρ) (by linarith)] with L growth
  intro I _ J a m K cover i u T e annulus multiplier count bound
  have lp : 0 < L := zero_lt_one.trans growth.1
  have cap (p : S) (hp : p ∈ T) :
      ((e p * nearWindowBox S (a i) p (windowPadding S L δ) : ℕ) : ℝ)
        ≤ (B:ℝ)*(C₁*L^(1+E)) := by
    rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast (bound p hp).2)
      (cover.nearSize i p (bound p hp).1).2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have size : (∑ p ∈ T, ((e p * nearWindowBox S (a i) p (windowPadding S L δ) : ℕ) : ℝ))
      ≤ (N:ℝ)*B*C₁*L^(1+E) := calc
    _ ≤ ∑ _p ∈ T, (B:ℝ)*(C₁*L^(1+E)) := sum_le_sum cap
    _ = (T.card:ℝ)*((B:ℝ)*(C₁*L^(1+E))) := by simp
    _ ≤ _ := by
      have q := mul_le_mul_of_nonneg_right
        (show (T.card:ℝ) ≤ N by exact_mod_cast count)
        (show 0 ≤ (B:ℝ)*(C₁*L^(1+E)) by positivity)
      exact q.trans_eq (by ring)
  have target : L^(1+ρ) ≤ (u:ℝ)*(index S (a i):ℝ) := by
    rw [Real.rpow_add lp,Real.rpow_one,mul_comm L]
    exact mul_le_mul multiplier annulus lp.le (Nat.cast_nonneg _)
  exact_mod_cast (size.trans_lt (growth.2.trans_le target))

omit [Fintype I] in
/-- The selected assignment sends every low regular ray dilation --
and only rays when the mixed copies are exterior -- into small boxes.
The degree cap then follows from the actual ray degree and the
support bound of the filter; no counts of assignments enter. -/
theorem inverseWindowFibreCap {ι : Type}
    (positions small : Finset (WindowBoxTag S J I))
    (H e : WindowBoxTag S J I → ℕ) (P : WindowBoxTag S J I → Polynomial ℤ)
    (inside : Finset ι) (cover : inside → WindowBoxTag S J I) (degree : ι → ℕ)
    (w : ℕ) (coverSmall : ∀ i, cover i ∈ small)
    (rayRoom : ∑ i ∈ inside, degree i ≤ w)
    (high : ∀ k ∈ positions, w < H k)
    (smallZero : ∀ k ∈ small, e k = 0)
    (filterCap : ∀ k ∈ positions, 1 ≤ (P k).natDegree ∧ e k ≤ (P k).natDegree) :
    ∀ k ∈ positions,
      e k*H k+(∑ i : inside with cover i = k, degree i.val) ≤ H k*(P k).natDegree := by
  intro k hk
  by_cases sk : k ∈ small
  · rw [smallZero k sk,zero_mul,zero_add]
    have subtotal : ∑ i : inside with cover i = k, degree i.val ≤ ∑ i ∈ inside, degree i := by
      rw [← sum_attach inside degree]
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_attach _ _
      · intro i _ _
        exact Nat.zero_le _
    exact subtotal.trans (rayRoom.trans ((high k hk).le.trans
      (Nat.le_mul_of_pos_right _ (filterCap k hk).1)))
  · have empty : ((univ : Finset inside).filter (fun i => cover i = k)) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      exact sk ((mem_filter.mp hi).2 ▸ coverSmall i)
    rw [empty,sum_empty,add_zero,mul_comm (e k)]
    exact Nat.mul_le_mul_left _ (filterCap k hk).2

end ArticleI.Manuscript
