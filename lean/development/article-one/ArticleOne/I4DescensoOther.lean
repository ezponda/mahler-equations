import ArticleOne.I4DescensoMajor
namespace I4Descenso
open NumberField Real Finset
open PowerSeries (coeff)
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {Z A : PS} {x w d k : ℕ} {Λ : ℝ}

theorem PrefixWindow.other (h : PrefixWindow Z A x w d k Λ) {T : ℝ} (tp : 0 ≤ T)
    (β : K) (z : ℕ → ℤ) (clear : ∀ n < x-w, (z n:ℚ) = d*coeff n Z)
    (v : InfinitePlace K) (unit : v β ≤ 1)
    (arch : ∀ n, v ((coeff n Z:ℚ):K) + v ((coeff n A:ℚ):K) ≤ exp Λ*(1+n:ℝ)^k) :
    v (commonPrefix β z x w) ≤ exp (tailExponent k T*Λ) := by
  have one := h.one
  have pos := h.width
  have gap := h.gap
  have xp : (x:ℝ) ≤ exp Λ := (log_le_iff_le_exp (by exact_mod_cast (show 0 < x by omega))).mp h.size
  have dp : (d:ℝ) ≤ exp Λ := (log_le_iff_le_exp (by exact_mod_cast h.pos)).mp h.denom
  let B := exp Λ * (exp Λ * (exp Λ)^k)
  have bound (n) (hn : n ∈ range (x-w)) : v ((z n:K)*β^(x-w/2-n)) ≤ B := by
    have mem := mem_range.mp hn
    have eq := congrArg (fun q : ℚ => (q:K)) (clear n mem)
    simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast] at eq
    rw [map_mul,map_pow,eq,map_mul,infiniteNat]
    apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (apply_nonneg _ _) unit)).trans
    have le : 1+(n:ℝ) ≤ exp Λ := (show 1+(n:ℝ) ≤ x by
      exact_mod_cast (show 1+n ≤ x by omega)).trans xp
    exact mul_le_mul dp ((le_add_of_nonneg_right (apply_nonneg _ _)).trans
      ((arch n).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) le k) (exp_pos _).le))) (apply_nonneg _ _) (exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq,commonPrefix,map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [InfinitePlace.norm_embedding_eq]
  refine (sum_le_sum bound).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  have lt : (↑(x-w):ℝ) ≤ exp Λ := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans xp
  unfold B
  apply (mul_le_mul_of_nonneg_right lt (by positivity : 0 ≤ exp Λ*(exp Λ*exp Λ^k))).trans
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  unfold tailExponent
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem Packet.other (h : Packet K Z A x w d k Λ) {T : ℝ} (tp : 0 ≤ T)
    (β : K) (z : ℕ → ℤ) (clear : ∀ n < x-w, (z n:ℚ) = d*coeff n Z)
    (v : InfinitePlace K) (unit : v β ≤ 1) :
    v (commonPrefix β z x w) ≤ exp (tailExponent k T*Λ) :=
  h.window.other tp β z clear v unit (fun n => (h.localBound n).1 v)

end
end I4Descenso
