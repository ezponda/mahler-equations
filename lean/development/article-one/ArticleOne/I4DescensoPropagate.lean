import ArticleOne.I4DescensoCompare
namespace I4Descenso
open NumberField Real Finset
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {α : K}

theorem minRate (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Place K, mag v α < 1 → r ≤ -log (mag v α) := by
  let V := ((univ : Finset (InfinitePlace K)).disjSum (contracting α ne)).filter
    (fun v => mag v α < 1)
  have incl (v : Place K) (lt : mag v α < 1) : v ∈ V := by
    refine mem_filter.mpr ⟨?_,lt⟩
    cases v with
    | inl v => exact inl_mem_disjSum.mpr (mem_univ _)
    | inr v => exact inr_mem_disjSum.mpr ((memContracting ne v).mpr lt)
  obtain ⟨a,ha⟩ := ex
  obtain ⟨v,hv,low⟩ := V.exists_min_image (fun u => -log (mag u α)) ⟨a,incl a ha⟩
  exact ⟨_,neg_pos.mpr (log_neg (mag_pos v ne) (mem_filter.mp hv).2),fun u lt => low u (incl u lt)⟩

theorem propagate (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) (k : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (Z A : PS) (x w d : ℕ) (H L : ℝ) (out : Place K → ℝ),
      Packet K Z A x w d k (H+L) → 2*w ≤ x → H ≤ ε*w → L ≤ ε*w →
      (∀ v, mag v α < 1 → out v ≤ exp L * readAt v α A) →
      (∀ v, mag v α < 1 → readAt v α Z ≤ exp L * mag v α^(2*x)) →
      ∀ v, mag v α < 1 → out v ≤ (mag v α)^((w:ℝ)/2) := by
  obtain ⟨r,rp,low⟩ := minRate ne ex
  obtain ⟨e,B,ep,bp,step⟩ := prefixEstimate ne ex k
  let ε := min (e/2) ((r/2)/(2*B+1))
  have pos : 0 < ε := by unfold ε; positivity
  have allow : 2*ε ≤ e := by linarith [show ε ≤ e/2 from min_le_left _ _]
  have reserve : (2*B+1)*ε ≤ r/2 := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨ε,pos,?_⟩
  intro Z A x w d H L out packet space small loss clear input
  let V := {v : Place K // mag v α < 1}
  have eq (v : Place K) (n : ℕ) :
      exp (- -log (mag v α) * (n:ℝ)) = mag v α^n := by
    rw [neg_neg,mul_comm,exp_nat_mul,exp_log (mag_pos v ne)]
  have result := uniformStep (x := x) (w := w) (fun v : V => -log (mag v.val α))
    (fun v => readAt v.val α Z) (fun v => readAt v.val α A) (fun v => out v.val)
    (fun v => low v.val v.property) pos bp.le allow reserve small loss (by
      intro cost z v
      have all (u) (lt : mag u α < 1) : readAt u α Z ≤ mag u α^(x+w) := by
        rw [← eq,Nat.cast_add]
        exact z ⟨u,lt⟩
      rw [sub_eq_add_neg,← neg_mul,exp_add,eq]
      exact step Z A x w d _ packet cost all v.val v.property)
    (fun v => clear _ v.property) (by
      intro v
      have b := input _ v.property
      rw [← eq,Nat.cast_mul,Nat.cast_ofNat] at b
      exact b) space
  intro v lt
  rw [rpow_def_of_pos (mag_pos v ne)]
  simpa only [neg_neg] using result ⟨v,lt⟩
end
end I4Descenso
