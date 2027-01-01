import ArticleOne.I4DescensoEval
import ArticleOne.I4DescensoPrefix
namespace I4Descenso
open ArticleI ArticleI.Manuscript NumberField Real Mesh
open PowerSeries (coeff)
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {E : Type*} [NormedField E] [CharZero E]
  {I : Type} {S : Alphabet} {J budget Q p d B : ℕ} {ρ δ m : ℝ} {q : ℚ}

theorem Cost.place (h : Cost d B q) (dp : 0 < d) (v : Place K) :
    mag v (q:K) ≤ max (B:ℝ) ((d:ℝ)^placeDegree K) := by
  cases v with
  | inl v => exact (h.arch dp v).trans (le_max_left _ _)
  | inr v => exact (h.finite dp v).trans (le_max_right _ _)

def SeriesCost (Z : PS) (C : ℕ) :=
  ∀ n : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ (n+2)^C ∧ Cost d ((n+2)^C) (coeff n Z)

theorem SeriesCost.atPlace {Z : PS} {C : ℕ} (h : SeriesCost Z C)
    (v : Place K) (φ : K →+* E) (norm : ∀ a, ‖φ a‖ = mag v a) :
    CoeffAt E Z ((2:ℝ)^placePower K C) (placePower K C) := by
  intro n
  obtain ⟨d,dp,bd,cost⟩ := h n
  have q := cost.place dp v
  rw [← norm,map_ratCast] at q
  apply q.trans
  rw [← mul_pow]
  have b : ((↑((n+2)^C)):ℝ) ≤ (2*(1+n:ℝ))^C := by
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
  have low : 1 ≤ 2*(1+n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine max_le (b.trans (pow_le_pow_right₀ low (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))) ?_
  exact (pow_le_pow_left₀ (Nat.cast_nonneg d) ((Nat.cast_le.mpr bd).trans b) _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ low (Nat.mul_le_mul_left _ (Nat.le_succ _)))

theorem inputCost [Fintype I] (A : Data S I) (growth : A.WeightBound p) :
    ∃ C : ℕ, ∀ i, SeriesCost (input A.columns i) C := by
  obtain ⟨C,cost⟩ := pieces A growth
  refine ⟨C,fun i n => ?_⟩
  obtain ⟨d,dp,le,read⟩ := cost n
  exact ⟨d,dp,le,read.full i n le_rfl⟩

def filterPower (cat : Catalogue S budget (boxes S J)) := (1+cat.mass)*boxes S J

theorem sideCost (cat : Catalogue S budget (boxes S J)) (M : Mesh S J Q δ ρ m)
    (qp : 0 < Q) (b : Bool) : SeriesCost (M.filterSide cat b) (filterPower cat) :=
  fun n => ⟨1,by decide,Nat.one_le_pow _ _ (by omega),filterCost cat M qp b n n le_rfl⟩

theorem filterRatio (cat : Catalogue S budget (boxes S J)) (M : Mesh S J Q δ ρ m)
    (qp : 0 < Q) (v : Place K) (d : ℕ) (dp : 0 < d) :
    mag v ((d:K)/((coeff 0 (M.filterSide cat false):ℚ):K)) ≤
      (d:ℝ)*((2:ℝ)^placePower K (filterPower cat)) := by
  obtain ⟨z,eq,cap⟩ := filterCost cat M qp false 0 0 le_rfl
  rw [Nat.cast_one,one_mul] at eq
  have zn : z ≠ 0 := fun h => filterNonzero M cat qp false (by rw [← eq,h,Int.cast_zero])
  have val : (0:ℝ) < z.natAbs := by exact_mod_cast Int.natAbs_pos.mpr zn
  have upper : (z.natAbs:ℝ) ≤ 2^filterPower cat := by exact_mod_cast cap
  rw [← eq,Rat.cast_intCast]
  cases v with
  | inl v =>
    change v _ ≤ _
    rw [map_div₀,infiniteNat,infiniteInt]
    exact (div_le_self (by positivity) (by exact_mod_cast Int.natAbs_pos.mpr zn)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  | inr v =>
    change v _ ≤ _
    have same : v (z:K) = v (z.natAbs:K) := by
      rw [Nat.cast_natAbs]
      rcases le_total 0 z with h|h
      · rw [abs_of_nonneg h]
      rw [abs_of_nonpos h,Int.cast_neg,map_neg_eq_map]
    rw [map_div₀,same]
    have low := finiteLower v (Int.natAbs_pos.mpr zn)
    have small : v (d:K) ≤ 1 := by simpa using finiteInt v (d:ℤ)
    have b : (z.natAbs:ℝ)^placeDegree K ≤ (2:ℝ)^placePower K (filterPower cat) :=
      (pow_le_pow_left₀ val.le upper _).trans (by
        rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    apply (div_le_iff₀ (map_pos_of_ne_zero v (Nat.cast_ne_zero.mpr (Int.natAbs_pos.mpr zn).ne'))).mpr
    exact small.trans (low.trans (mul_le_mul_of_nonneg_right
      (b.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast dp))) (apply_nonneg _ _)))
end
end I4Descenso
