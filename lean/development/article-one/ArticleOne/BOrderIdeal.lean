import ArticleOne.BBlocks
noncomputable section
namespace I6B
open ArticleI PowerSeries
variable {I : Type}

theorem order_ideal (f : I → PowerSeries K) (w : ℕ∞) (le : ∀ i, w ≤ (f i).order)
    {u : PowerSeries K} (hu : u ∈ Ideal.span (Set.range f)) : w ≤ u.order := by
  apply PowerSeries.le_order
  intro n hn
  have H : Ideal.span (Set.range f) ≤ Ideal.span ({X^(n+1)} : Set (PowerSeries K)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    apply X_pow_dvd_iff.mpr
    intro m hm
    exact coeff_of_lt_order _ ((show (m : ℕ∞) ≤ n by exact_mod_cast Nat.le_of_lt_succ hm).trans_lt
      (hn.trans_le (le i)))
  exact X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp (H hu)) n (Nat.lt_succ_self _)

theorem order_rotate (f : PowerSeries K) {z : K} (hz : z ≠ 0) :
    (rescale z f).order = f.order := by
  apply le_antisymm
  · apply PowerSeries.le_order
    intro n h
    have H := coeff_of_lt_order n h
    rw [coeff_rescale] at H
    exact (mul_eq_zero.mp H).resolve_left (pow_ne_zero _ hz)
  · apply PowerSeries.le_order
    intro n h
    rw [coeff_rescale,coeff_of_lt_order n h,mul_zero]

theorem order_clear (f : PowerSeries K) {M : ℕ} (hm : 0 < M) (d : ℕ) :
    ((1-X^M)^d * f).order = f.order := by
  have H : coeff 0 ((1-X^M : PowerSeries K)^d) ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff]
    simp [zero_pow hm.ne']
  have E := PowerSeries.order_le _ H
  rw [Nat.cast_zero] at E
  rw [order_mul,le_antisymm E zero_le,zero_add]
end I6B
