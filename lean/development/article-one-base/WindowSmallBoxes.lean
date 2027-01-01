import WindowOrderedGaps

/-! The finite small boxes obtained by rounding the upper corners of a
mesh in weighted logarithmic coordinates. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

private theorem windowLogPrimePos (S : Alphabet) (hs : PrimeSet S) (p : S) :
    0 < Real.log p.val := Real.log_pos (by exact_mod_cast (hs p p.property).one_lt)

noncomputable def smallWindowExponents (S : Alphabet) (L m : ℝ) (cell : S → ℕ) : S →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => ⌈(cell p : ℝ)*m*Real.log L/Real.log p.val⌉₊)

noncomputable def smallWindowCells (S : Alphabet) (J : ℕ) (m U : ℝ) :
    Finset (S → Fin J) :=
  univ.filter (fun cell => (∀ p : S, 0 < (cell p).val) ∧ (∑ p : S, ((cell p).val : ℝ)*m) ≤ U)

theorem smallWindowCells_card (S : Alphabet) (J : ℕ) (m U : ℝ) :
    (smallWindowCells S J m U).card ≤ J^S.card := by
  unfold smallWindowCells
  simpa using card_le_card (filter_subset _ (univ : Finset (S → Fin J)))

/-- The box logarithm is bounded below by the weighted upper corner
and above by the same corner plus the fixed rounding cost. -/
theorem smallWindowBox_logBounds (S : Alphabet) (hs : PrimeSet S) (L m : ℝ)
    (large : 1 < L) (mp : 0 < m) (cell : S → ℕ) :
    let b := index S (smallWindowExponents S L m cell)
    let upper := (∑ p : S, (cell p : ℝ)*m)*Real.log L
    upper ≤ Real.log b ∧ Real.log b ≤ upper + ∑ p : S, Real.log p.val := by
  dsimp only
  rw [windowLogIndex S hs,Finset.sum_mul,← Finset.sum_add_distrib]
  constructor
  · apply sum_le_sum
    intro p _
    change (cell p : ℝ)*m*Real.log L ≤
      Real.log p.val * (⌈(cell p : ℝ)*m*Real.log L/Real.log p.val⌉₊ : ℝ)
    rw [mul_comm (Real.log p.val),← div_le_iff₀ (windowLogPrimePos S hs p)]
    exact Nat.le_ceil _
  · apply sum_le_sum
    intro p _
    let x := (cell p : ℝ)*m*Real.log L/Real.log p.val
    have xp : 0 ≤ x := div_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) mp.le) (Real.log_pos large).le)
      (windowLogPrimePos S hs p).le
    have rounded : (⌈x⌉₊ : ℝ) ≤ x+1 := (Nat.ceil_lt_add_one xp).le
    have h := mul_le_mul_of_nonneg_left rounded (windowLogPrimePos S hs p).le
    have shape : Real.log p.val*x = (cell p : ℝ)*m*Real.log L := by
      dsimp [x]
      field_simp [(windowLogPrimePos S hs p).ne']
    rw [mul_add,mul_one,shape] at h
    exact h

/-- A point in the small simplex determines a cell in a fixed finite
catalogue and divides its rounded upper corner. The caps compare
weighted coordinates on the same logarithmic scale. -/
theorem smallWindowCell_coverWithRatio (S : Alphabet) (hs : PrimeSet S) (L m U : ℝ) (J : ℕ)
    (large : 1 < L) (mp : 0 < m) (room : U+m < (J:ℝ)*m)
    (a : S →₀ ℕ) (small : Real.log (index S a) ≤ U*Real.log L) :
    ∃ cell ∈ smallWindowCells S J m (U+S.card*m),
      (∀ p : S, a p ≤ smallWindowExponents S L m (fun q => (cell q).val) p) ∧
      (index S a ∣ index S (smallWindowExponents S L m (fun q => (cell q).val))) ∧
      (index S (smallWindowExponents S L m (fun q => (cell q).val)) : ℝ) ≤
        (index S a : ℝ) * (Real.exp (∑ p : S, Real.log p.val) * L^((S.card:ℝ)*m)) := by
  let T := Real.log L
  have Tp : 0 < T := Real.log_pos large
  let x (p : S) := (Real.log p.val * (a p : ℝ))/(m*T)
  have xp (p : S) : 0 ≤ x p := by
    exact div_nonneg (mul_nonneg (windowLogPrimePos S hs p).le (Nat.cast_nonneg _)) (mul_nonneg mp.le Tp.le)
  have units (p : S) : x p*m = Real.log p.val*(a p : ℝ)/T := by
    dsimp [x]
    field_simp [mp.ne',Tp.ne']
  have total : ∑ p : S, x p*m ≤ U := by
    simp only [units,← sum_div,← windowLogIndex S hs]
    exact (div_le_iff₀ Tp).mpr small
  have single (p : S) : x p*m ≤ U :=
    (single_le_sum (fun q _ => mul_nonneg (xp q) mp.le) (mem_univ p)).trans total
  let cell (p : S) : Fin J := ⟨⌊x p⌋₊+1,by
    have low := Nat.floor_le (xp p)
    have cap : ((⌊x p⌋₊+1 : ℕ) : ℝ)*m < (J:ℝ)*m := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right low mp.le,single p]
    exact_mod_cast (lt_of_mul_lt_mul_right cap mp.le)⟩
  have shape (p : S) : ((cell p).val : ℝ)*m ≤ x p*m+m := by
    change ((⌊x p⌋₊+1 : ℕ) : ℝ)*m ≤ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right (Nat.floor_le (xp p)) mp.le]
  have ok : cell ∈ smallWindowCells S J m (U+S.card*m) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun _ => Nat.succ_pos _,?_⟩
    calc
      _ ≤ ∑ p : S, (x p*m+m) := sum_le_sum (fun p _ => shape p)
      _ ≤ _ := by
        simpa [sum_add_distrib] using add_le_add_right total ((S.card:ℝ)*m)
  let b := smallWindowExponents S L m (fun q => (cell q).val)
  have cover (p : S) : a p ≤ b p := by
    have ceil : (a p : ℝ) ≤ ((cell p).val:ℝ)*m*T/Real.log p.val := by
      have step : x p < ((cell p).val : ℝ) := by
        simpa [cell] using Nat.lt_floor_add_one (x p)
      have ht := (div_lt_iff₀ (mul_pos mp Tp)).mp step
      apply le_of_lt
      apply (lt_div_iff₀ (windowLogPrimePos S hs p)).mpr
      simpa only [mul_assoc,mul_comm (a p : ℝ)] using ht
    have hc := ceil.trans (Nat.le_ceil (((cell p).val:ℝ)*m*T/Real.log p.val))
    exact_mod_cast hc
  have divides : index S a ∣ index S b := by
    apply (Nat.factorization_le_iff_dvd (indexPos hs a).ne' (indexPos hs b).ne').mp
    intro p
    by_cases hp : p ∈ S
    · change (index S a).factorization (⟨p,hp⟩ : S).val ≤ (index S b).factorization (⟨p,hp⟩ : S).val
      rw [indexFactor hs,indexFactor hs]
      exact cover ⟨p,hp⟩
    · have zero (u : S →₀ ℕ) : (index S u).factorization p = 0 := by
        unfold index
        rw [Nat.factorization_prod_apply (fun (q : S) _ => pow_ne_zero _ (hs q q.property).ne_zero)]
        simp [Nat.factorization_pow,fun q : S => (hs q q.property).factorization,
          Finsupp.single_eq_of_ne,show ∀ q : S, p ≠ q.val from fun q eq => hp (eq.symm ▸ q.property)]
      rw [zero,zero]


  have smallSum : (∑ p : S, ((cell p).val:ℝ)*m) ≤
      Real.log (index S a)/T + (S.card:ℝ)*m := by
    calc
      _ ≤ ∑ p : S, (x p*m+m) := sum_le_sum (fun p _ => shape p)
      _ = _ := by
        simp only [units,sum_add_distrib,← sum_div,← windowLogIndex S hs]
        simp
  have lg := (smallWindowBox_logBounds S hs L m large mp (fun p => (cell p).val)).2
  have upper : Real.log (index S b) ≤ Real.log (index S a) +
      (∑ p : S, Real.log p.val) + ((S.card:ℝ)*m)*T := by
    have d := mul_le_mul_of_nonneg_right smallSum Tp.le
    rw [add_mul,div_mul_cancel₀ _ Tp.ne'] at d
    linarith
  have h := Real.exp_le_exp.mpr upper
  rw [Real.exp_add,Real.exp_add,Real.exp_log (by exact_mod_cast indexPos hs b),
    Real.exp_log (by exact_mod_cast indexPos hs a),mul_assoc,
    mul_comm ((S.card:ℝ)*m) T,← Real.rpow_def_of_pos (zero_lt_one.trans large)] at h
  exact ⟨cell,ok,cover,divides,h⟩

/-- The divisibility-only form of the small-cell estimate. -/
theorem smallWindowCell_cover (S : Alphabet) (hs : PrimeSet S) (L m U : ℝ) (J : ℕ)
    (large : 1 < L) (mp : 0 < m) (room : U+m < (J:ℝ)*m)
    (a : S →₀ ℕ) (small : Real.log (index S a) ≤ U*Real.log L) :
    ∃ cell ∈ smallWindowCells S J m (U+S.card*m),
      (∀ p : S, a p ≤ smallWindowExponents S L m (fun q => (cell q).val) p) ∧
      index S a ∣ index S (smallWindowExponents S L m (fun q => (cell q).val)) := by
  obtain ⟨cell,mem,cover,divides,_⟩ := smallWindowCell_coverWithRatio S hs L m U J large mp room a small
  exact ⟨cell,mem,cover,divides⟩

end ArticleI.Manuscript
