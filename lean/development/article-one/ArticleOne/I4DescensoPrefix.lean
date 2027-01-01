import ArticleOne.I4DescensoDecay
namespace I4Descenso
open NumberField Real Finset
noncomputable section
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {α : K}

def totalCost (α : K) (ne : α ≠ 0) (B : ℝ) :=
  ((∑ v : InfinitePlace K, (v.mult:ℝ)) + (contracting α ne).card)*B

theorem logTotal (ne : α ≠ 0) (B Λ q : ℝ) :
    (∑ v : InfinitePlace K, (v.mult:ℝ)*(B*Λ-q*decay (v α))) +
    (∑ v ∈ contracting α ne, (B*Λ-q*decay (v α))) =
    totalCost α ne B*Λ-q*aggregate α ne := by
  simp only [totalCost,aggregate,mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_add,Finset.mul_sum,add_mul,Finset.sum_mul]
  simp only [mul_assoc,mul_left_comm]
  ring

theorem prefixEstimateAtContracting (ne : α ≠ 0) (existsV : ∃ v : Place K, mag v α < 1) (k : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧
      ∀ (Z A : PS) (x w d : ℕ) (Λ : ℝ), PrefixWindow Z A x w d k Λ → ContractingLocal α Z A (exp Λ) k → Λ ≤ ε*w →
      (∀ v : Place K, mag v α < 1 → readAt v α Z ≤ mag v α^(x+w)) →
      ∀ v : Place K, mag v α < 1 → readAt v α A ≤ exp (B*Λ)*mag v α^w := by
  obtain ⟨T,tp,cap⟩ := tailCeiling ne k
  let B := tailExponent k T
  have bp : 0 < B := by unfold B tailExponent; positivity
  let C := totalCost α ne B
  have cp : 0 ≤ C := by unfold C totalCost; positivity
  let r := aggregate α ne
  have rp : 0 < r := aggregatePos ne existsV
  let ε := min (1/3) (r/(6*C+1))
  have ep : 0 < ε := by unfold ε; positivity
  refine ⟨ε,B,ep,bp,?_⟩
  intro Z A x w d Λ h bounds small input
  obtain ⟨z,clear⟩ := h.lift
  have bound (v : Place K) (lt : mag v α < 1) :=
    h.chart ne v lt T tp (cap v lt) z clear bounds (input v lt)
  have localBound (v : Place K) (lt : mag v α < 1) :
      mag v (commonPrefix α⁻¹ z x w) ≤ exp (B*Λ-((w/2:ℕ):ℝ)*decay (mag v α)) :=
    (bound v lt).1.trans_eq (localLog (mag_pos v ne) lt _)
  have one := h.one
  have wide : 3 ≤ w := by
    have le := mul_le_mul_of_nonneg_right (show ε ≤ 1/3 from min_le_left _ _) (Nat.cast_nonneg w)
    exact_mod_cast (show (3:ℝ) ≤ w by linarith)
  have loss : 6*C*Λ ≤ r*w := by
    have le := (le_div_iff₀ (by positivity : 0 < 6*C+1)).mp (show ε ≤ r/(6*C+1) from min_le_right _ _)
    have b := mul_le_mul_of_nonneg_right le (Nat.cast_nonneg w)
    nlinarith [mul_le_mul_of_nonneg_left small cp,mul_nonneg ep.le (Nat.cast_nonneg (α := ℝ) w)]
  have zero : commonPrefix α⁻¹ z x w = 0 := by
    apply commonZero α⁻¹ z x w (contracting α ne) (coverContracting ne)
      (fun v => B*Λ-((w/2:ℕ):ℝ)*decay (v α))
      (fun v => B*Λ-((w/2:ℕ):ℝ)*decay (v α)) ?_ ?_ C Λ r rp wide loss ?_
    · intro v
      by_cases lt : v α < 1
      · exact localBound (.inl v) lt
      have le := le_of_not_gt lt
      have zd : decay (v α) = 0 := max_eq_left (neg_nonpos.mpr (log_nonneg le))
      rw [zd,mul_zero,sub_zero]
      exact h.other tp _ z clear v (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ le)
        (fun n => (bounds n).1 v)
    · intro v hv
      exact localBound (.inr v) ((memContracting ne v).mp hv)
    · exact (logTotal ne B Λ _).le
  exact fun v lt => (bound v lt).2 zero
theorem prefixEstimate (ne : α ≠ 0) (existsV : ∃ v : Place K, mag v α < 1) (k : ℕ) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧
      ∀ (Z A : PS) (x w d : ℕ) (Λ : ℝ), Packet K Z A x w d k Λ → Λ ≤ ε*w →
      (∀ v : Place K, mag v α < 1 → readAt v α Z ≤ mag v α^(x+w)) →
      ∀ v : Place K, mag v α < 1 → readAt v α A ≤ exp (B*Λ)*mag v α^w := by
  obtain ⟨ε,B,ep,bp,h⟩ := prefixEstimateAtContracting ne existsV k
  refine ⟨ε,B,ep,bp,fun Z A x w d Λ pack => h Z A x w d Λ pack.window ?_⟩
  exact fun n => ⟨(pack.localBound n).1,fun v _ => (pack.localBound n).2 v⟩

end
end I4Descenso
