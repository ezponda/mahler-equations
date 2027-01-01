import WindowPadding

/-! Quantitative sizes of the near boxes with the actual ceiling padding. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped Classical

theorem windowPadding_power_bounds (S : Alphabet) (hs : PrimeSet S) (L δ : ℝ)
    (large : 1 < L) (δp : 0 < δ) (p : S) :
    L^δ ≤ (p.val : ℝ)^(windowPadding S L δ p) ∧
      (p.val : ℝ)^(windowPadding S L δ p) ≤ (p.val : ℝ)*L^δ := by
  let T := Real.log L
  let w := Real.log p.val
  let d := δ*T/w
  have lp : 0 < L := zero_lt_one.trans large
  have pp : 0 < (p.val : ℝ) := by exact_mod_cast (hs p p.property).pos
  have wp : 0 < w := Real.log_pos (by exact_mod_cast (hs p p.property).one_lt)
  have dp : 0 ≤ d := div_nonneg (mul_nonneg δp.le (Real.log_pos large).le) wp.le
  have low := Nat.le_ceil d
  have up := (Nat.ceil_lt_add_one dp).le
  have eq : d*w = δ*T := div_mul_cancel₀ _ wp.ne'
  have eq₀ : (Real.exp (δ*T)) = L^δ := by
    rw [Real.rpow_def_of_pos lp]
    exact congrArg Real.exp (mul_comm δ _)
  have eq₁ : Real.exp ((⌈d⌉₊ : ℝ)*w) = (p.val : ℝ)^(windowPadding S L δ p) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos pp]
    exact congrArg Real.exp (mul_comm _ _)
  constructor
  · rw [← eq₀,← eq₁,Real.exp_le_exp,← eq]
    exact mul_le_mul_of_nonneg_right low wp.le
  · rw [← eq₁,← eq₀,← Real.exp_log pp,← Real.exp_add,Real.exp_le_exp]
    have h := mul_le_mul_of_nonneg_right up wp.le
    rw [add_mul,eq,one_mul] at h
    linarith

/-- At each near position the total logarithmic exponent gains
`(|S|-1)*δ`. All rounding constants are independent of the target
and the scale. -/
theorem windowNearBox_powerBounds (S : Alphabet) (hs : PrimeSet S)
    (L δ : ℝ) (large : 1 < L) (δp : 0 < δ)
    (a : S →₀ ℕ) (p : S) (present : 0 < a p) :
    ((index S a : ℝ)/(p.val : ℝ))*L^(((S.card-1:ℕ):ℝ)*δ) ≤
      (nearWindowBox S a p (windowPadding S L δ) : ℝ) ∧
    (nearWindowBox S a p (windowPadding S L δ) : ℝ) ≤
      (index S a : ℝ) * ((∏ q : S, (q.val : ℝ))*L^(((S.card-1:ℕ):ℝ)*δ)) := by
  let T := (univ : Finset S).erase p
  let pad := windowPadding S L δ
  have pp : 0 < p.val := (hs p p.property).pos
  have pos (q : S) : 0 < (q.val : ℝ) := by exact_mod_cast (hs q q.property).pos
  have leOne (q : S) : (1:ℝ) ≤ q.val := by exact_mod_cast Nat.one_le_of_lt (hs q q.property).pos
  have lp := zero_lt_one.trans large
  have divide : ((index S a / p.val : ℕ) : ℝ) = (index S a : ℝ)/(p.val : ℝ) := by
    have powD : p.val^1 ∣ index S a :=
      ((hs p p.property).pow_dvd_iff_le_factorization (indexPos hs a).ne').mpr
        (by rw [indexFactor hs]; exact present)
    have d : p.val ∣ index S a := by simpa only [pow_one] using powD
    exact Nat.cast_div d (Nat.cast_ne_zero.mpr pp.ne')
  have size := nearWindowBox_size S hs a p pad present
  have realSize : (nearWindowBox S a p pad : ℝ) =
      ((index S a : ℝ)/(p.val : ℝ)) * ∏ q ∈ T, (q.val : ℝ)^(pad q) := by
    rw [size,Nat.cast_mul,divide,Nat.cast_prod]
    simp only [Nat.cast_pow,T]
  have count : T.card = S.card-1 := by simp [T]
  have rpow : (L^δ)^T.card = L^(((S.card-1:ℕ):ℝ)*δ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul lp.le,count,mul_comm]
  have lower : (L^δ)^T.card ≤ ∏ q ∈ T, (q.val : ℝ)^(pad q) := by
    rw [← prod_const]
    apply prod_le_prod₀ (fun _ _ => Real.rpow_nonneg lp.le _)
    intro q _
    exact (windowPadding_power_bounds S hs L δ large δp q).1
  have upper : (∏ q ∈ T, (q.val : ℝ)^(pad q)) ≤
      (∏ q : S, (q.val : ℝ))*L^(((S.card-1:ℕ):ℝ)*δ) := by
    calc
      _ ≤ ∏ q ∈ T, (q.val : ℝ)*L^δ :=
        prod_le_prod₀ (fun _ _ => by positivity) (fun q _ => (windowPadding_power_bounds S hs L δ large δp q).2)
      _ = (∏ q ∈ T, (q.val : ℝ))*L^(((S.card-1:ℕ):ℝ)*δ) := by
        rw [prod_mul_distrib,prod_const,rpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (prod_le_prod_of_subset_of_one_le₀ (erase_subset _ _) (fun q _ => (pos q).le)
          (fun q _ _ => leOne q))
        (Real.rpow_nonneg lp.le _)
  rw [realSize]
  exact ⟨mul_le_mul_of_nonneg_left (rpow ▸ lower) (by positivity),
    (mul_le_mul_of_nonneg_left upper (by positivity)).trans (mul_le_mul_of_nonneg_right
      (div_le_self (Nat.cast_nonneg _) (leOne p)) (by positivity))⟩

end ArticleI.Manuscript
