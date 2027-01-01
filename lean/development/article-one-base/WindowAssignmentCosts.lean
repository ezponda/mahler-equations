import WindowTaggedCover
import WindowHeightMargins

/-! A least covering small box pays the actual quotient cost of every
interior dilation. Positions are chosen before the Taylor degree. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

variable {S : Alphabet} {I : Type} [Fintype I] {J : ℕ} {a : I → S →₀ ℕ}
variable {L δ m C₁ : ℝ} {K : ℕ}

def isSmallWindowBox : WindowBoxTag S J I → Prop
  | .inl _ => True
  | .inr _ => False

/-- Choose one covering box with the correct ratio bound. If a number
is in the small simplex, choose a smallest covering small box rather
than an arbitrary covering box. The size of an arbitrary small box
does not by itself give the ratio bound. -/
theorem TaggedCoverAt.chooseInterior (cover : TaggedCoverAt S J a L δ m C₁ K)
    (large : 1 < L) (δp : 0 < δ) (cp : 0 < C₁) (many : 2 ≤ S.card)
    (r : ℕ) (rp : 0 < r) (smooth : r.primeFactors ⊆ S)
    (covered : ∃ k ∈ windowBoxPositions S J a δ m, r ∣ windowBoxSize S a L δ m k) :
    ∃ k ∈ windowBoxPositions S J a δ m, r ∣ windowBoxSize S a L δ m k ∧
      (windowBoxSize S a L δ m k : ℝ) ≤ r*(C₁*L^((S.card:ℝ)*δ)) ∧
      ((r:ℝ) ≤ L^(1-δ) → isSmallWindowBox k) := by
  let H := windowBoxSize (J := J) S a L δ m
  let positions := windowBoxPositions S J a δ m
  let E := (((S.card-1:ℕ):ℝ)*δ)
  have Lp := zero_lt_one.trans large
  have E0 : 0 ≤ E := by positivity
  have power : (1-δ)+(S.card:ℝ)*δ = 1+E := by
    have card : (((S.card-1:ℕ):ℝ)) + 1 = S.card := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ S.card)
    dsimp only [E]
    nlinarith only [congrArg (fun x : ℝ => x*δ) card]
  by_cases low : (r:ℝ) ≤ L^(1-δ)
  · let possible := positions.filter (fun k => isSmallWindowBox k ∧ r ∣ H k)
    obtain ⟨c,hc,div,sc⟩ := cover.smallCover r rp smooth low
    have c0 : Sum.inl c ∈ possible := mem_filter.mpr ⟨hc,trivial,div⟩
    obtain ⟨k,hk,hmin⟩ := exists_min_image possible H ⟨_,c0⟩
    have hc' : (H k : ℝ) ≤ H (.inl c) := by exact_mod_cast hmin _ c0
    have margin : δ/4 ≤ (S.card:ℝ)*δ := by
      have l : (1:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast (show 1 ≤ S.card by omega)
      linarith [mul_le_mul_of_nonneg_right l δp.le]
    obtain ⟨hp,small,dvd⟩ := mem_filter.mp hk
    refine ⟨k,hp,dvd,hc'.trans (sc.trans ?_),fun _ => small⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le large.le margin) cp.le) (Nat.cast_nonneg _)
  · obtain ⟨k,hk,dvd⟩ := covered
    have upper : (H k : ℝ) ≤ C₁*L^(1+E) := by
      cases k with
      | inl c =>
        exact (cover.smallSize c hk).2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le large.le (by linarith)) cp.le)
      | inr j =>
        have mem : j ∈ (univ : Finset (I × S)).filter (fun j => 0 < a j.1 j.2) := by
          simpa [windowBoxPositions] using hk
        exact (cover.nearSize j.1 j.2 (mem_filter.mp mem).2).2
    refine ⟨k,hk,dvd,upper.trans ?_,fun h => (low h).elim⟩
    rw [← power,Real.rpow_add Lp]
    calc
      _ = L^(1-δ)*(C₁*L^((S.card:ℝ)*δ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_not_ge low) (by positivity)

/-- The actual allocation in the coefficient expansion satisfies
the same quotient bound. Its choice may depend on the occurrence
label, but it minimizes the size among eligible small labels. -/
theorem TaggedCoverAt.interiorRatioOfChoice (cover : TaggedCoverAt S J a L δ m C₁ K)
    (large : 1 < L) (δp : 0 < δ) (cp : 0 < C₁) (many : 2 ≤ S.card)
    (r : ℕ) (rp : 0 < r) (smooth : r.primeFactors ⊆ S)
    (k : WindowBoxTag S J I) (hk : k ∈ windowBoxPositions S J a δ m)
    (minimal : ∀ c, (Sum.inl c) ∈ windowBoxPositions S J a δ m →
      r ∣ windowBoxSize S a L δ m (.inl c) →
      windowBoxSize S a L δ m k ≤ windowBoxSize S a L δ m (.inl c)) :
    (windowBoxSize S a L δ m k : ℝ) ≤ r*(C₁*L^((S.card:ℝ)*δ)) := by
  let H := windowBoxSize (J := J) S a L δ m
  let E := (((S.card-1:ℕ):ℝ)*δ)
  have Lp := zero_lt_one.trans large
  have E0 : 0 ≤ E := by positivity
  have power : (1-δ)+(S.card:ℝ)*δ = 1+E := by
    have card : (((S.card-1:ℕ):ℝ)) + 1 = S.card := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ S.card)
    dsimp only [E]
    nlinarith only [congrArg (fun x : ℝ => x*δ) card]
  by_cases low : (r:ℝ) ≤ L^(1-δ)
  · obtain ⟨c,hc,div,sc⟩ := cover.smallCover r rp smooth low
    have chosen : (H k : ℝ) ≤ H (.inl c) := by exact_mod_cast minimal c hc div
    have margin : δ/4 ≤ (S.card:ℝ)*δ := by
      have l : (1:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast (show 1 ≤ S.card by omega)
      linarith [mul_le_mul_of_nonneg_right l δp.le]
    exact chosen.trans (sc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le large.le margin) cp.le) (Nat.cast_nonneg _)))
  · have upper : (H k : ℝ) ≤ C₁*L^(1+E) := by
      cases k with
      | inl c =>
        exact (cover.smallSize c hk).2.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le large.le (by linarith)) cp.le)
      | inr j =>
        have mem : j ∈ (univ : Finset (I × S)).filter (fun j => 0 < a j.1 j.2) := by
          simpa [windowBoxPositions] using hk
        exact (cover.nearSize j.1 j.2 (mem_filter.mp mem).2).2
    rw [← power,Real.rpow_add Lp] at upper
    exact upper.trans (by
      rw [show C₁*(L^(1-δ)*L^((S.card:ℝ)*δ)) = L^(1-δ)*(C₁*L^((S.card:ℝ)*δ)) by ring]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge low) (by positivity))

/-- Each retained interior Taylor degree is bounded by the chosen
box-to-dilation ratio and the fixed conductor and filter-degree caps. -/
theorem windowInteriorTaylorBound {r s t H f cap : ℕ} (sp : 0 < s)
    (rEq : r = f*s) (term : t*s ≤ H*cap)
    {C L δ : ℝ} (ratio : (H:ℝ) ≤ r*(C*L^δ)) :
    (t:ℝ) ≤ ((f:ℝ)*cap)*C*L^δ := by
  have h : (t:ℝ)*s ≤ (H:ℝ)*cap := by exact_mod_cast term
  have mul := h.trans (mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg _))
  rw [rEq,Nat.cast_mul] at mul
  have sPos : 0 < (s:ℝ) := by exact_mod_cast sp
  have form : (((f:ℝ)*s)*(C*L^δ))*cap = (((f:ℝ)*cap)*C*L^δ)*s := by ring
  exact le_of_mul_le_mul_right (mul.trans_eq form) sPos

/-- The irrelevance of the individual box sizes to the exponent bound:
all chosen interior degrees pass the first sieve cutoff. -/
theorem windowInteriorTaylorSieve (f₀ d₀ : ℕ) (C σ ρ : ℝ) (margin : σ < ρ) :
    ∀ᶠ L : ℝ in atTop, ∀ (t s H f cap : ℕ), 0 < f → 0 < s → f ≤ f₀ → cap ≤ d₀ →
      t*s ≤ H*cap → (H : ℝ) ≤ (f*s : ℕ)*(C*L^σ) → t ≤ ⌊L^ρ⌋₊ := by
  have growth := windowPowerMargin ((f₀:ℝ)*d₀*C) σ ρ margin
  filter_upwards [growth] with L grow
  intro t s H f cap fp sp ff cc term ratio
  have base := windowInteriorTaylorBound sp (rEq := rfl) term ratio
  have cpos : 0 ≤ C*L^σ := by
    by_contra! h
    have n : (0:ℝ) ≤ ((f*s : ℕ):ℝ) := by positivity
    have p : 0 < ((f*s : ℕ):ℝ) := by exact_mod_cast Nat.mul_pos fp sp
    exact (mul_neg_of_pos_of_neg p h).not_ge ((show (0:ℝ) ≤ H by positivity).trans ratio)
  have mm : ((f:ℝ)*cap) ≤ (f₀:ℝ)*d₀ := by exact_mod_cast Nat.mul_le_mul ff cc
  apply Nat.le_floor
  have hc := mul_le_mul_of_nonneg_right mm cpos
  rw [← mul_assoc,← mul_assoc] at hc
  exact (base.trans hc).trans grow.2.le

/-- Exterior dilations use the lower simplex cutoff and the bound on
the actual output degree, with the full conductor cost retained. -/
theorem TaggedCoverAt.exteriorTaylorBound (cover : TaggedCoverAt S J a L δ m C₁ K)
    (large : 1 < L) (ρ C : ℝ) (f s t : ℕ)
    (fp : 0 < f) (sp : 0 < s) (smooth : (f*s).primeFactors ⊆ S)
    (outside : ∀ k ∈ windowBoxPositions S J a δ m, ¬ f*s ∣ windowBoxSize S a L δ m k)
    (degree : ((t*s:ℕ):ℝ) ≤ C*L^(1+ρ)) :
    (t:ℝ) ≤ ((f:ℝ)*C)*L^(ρ+δ) := by
  have Lp : 0 < L := zero_lt_one.trans large
  have ext := (cover.exterior (f*s) (Nat.mul_pos fp sp) smooth outside).1
  rw [Nat.cast_mul] at ext degree
  have mul := mul_le_mul_of_nonneg_left ext.le (Nat.cast_nonneg t)
  have via : (t:ℝ)*L^(1-δ) ≤ (f:ℝ)*(C*L^(1+ρ)) :=
    mul.trans (by
      rw [show (t:ℝ)*((f:ℝ)*(s:ℝ)) = (f:ℝ)*((t:ℝ)*(s:ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left degree (Nat.cast_nonneg f))
  have pow : (ρ+δ)+(1-δ) = 1+ρ := by ring
  have fact : L^(1+ρ) = L^(ρ+δ)*L^(1-δ) := by
    rw [← Real.rpow_add Lp, pow]
  rw [fact] at via
  exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using via) (Real.rpow_pos_of_pos Lp _)

end ArticleI.Manuscript
