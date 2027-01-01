import WindowNearSize
import WindowSmallBoxes
import WindowOutsideBudget

/-! The canonical box labels and the estimates needed at the same scale. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

abbrev WindowBoxTag (S : Alphabet) (J : ℕ) (I : Type) := (S → Fin J) ⊕ (I × S)

def windowBoxSize (S : Alphabet) {I : Type} {J : ℕ} (a : I → S →₀ ℕ)
    (L δ m : ℝ) : WindowBoxTag S J I → ℕ
  | .inl c => index S (smallWindowExponents S L m (fun p => (c p).val))
  | .inr q => nearWindowBox S (a q.1) q.2 (windowPadding S L δ)

def windowBoxPositions (S : Alphabet) {I : Type} [Fintype I] (J : ℕ) (a : I → S →₀ ℕ)
    (δ m : ℝ) : Finset (WindowBoxTag S J I) :=
  (smallWindowCells S J m (1-δ+S.card*m)).disjSum (univ.filter fun q : I × S => 0 < a q.1 q.2)

def windowNearEmbedding (S : Alphabet) {I : Type} (J : ℕ) (i : I) :
    S ↪ WindowBoxTag S J I :=
  ⟨fun p => Sum.inr (i,p),by intro p q eq; cases eq; rfl⟩

theorem windowBoxPositions_bound (S : Alphabet) {I : Type} [Fintype I] (J : ℕ)
    (a : I → S →₀ ℕ) (δ m : ℝ) :
    (windowBoxPositions S J a δ m).card ≤ J^S.card + Fintype.card I*S.card := by
  rw [windowBoxPositions,card_disjSum]
  exact Nat.add_le_add (smallWindowCells_card S _ _ _) (by
    simpa using card_le_card (filter_subset _ (univ : Finset (I × S))))

/-- The box catalogue at a particular scale. Both the ratio to a
covered dilation and the separate small/near sizes are exposed. A
label specifies the near owner, independently of numerical equality
between box sizes. -/
structure TaggedCoverAt (S : Alphabet) {I : Type} [Fintype I] (J : ℕ) (a : I → S →₀ ℕ)
    (L δ m C₁ : ℝ) (K : ℕ) where
  positive : ∀ k ∈ windowBoxPositions S J a δ m, 0 < windowBoxSize S a L δ m k
  smooth : ∀ k ∈ windowBoxPositions S J a δ m,
    (windowBoxSize S a L δ m k).primeFactors ⊆ S
  padPos : ∀ p : S, 0 < windowPadding S L δ p
  padPowers : ∀ p : S, ⌊L^δ⌋₊ < p.val^(windowPadding S L δ p+1)
  nearSize : ∀ j p, 0 < a j p →
    (∀ i, (index S (a i) : ℝ) < windowBoxSize (J := J) S a L δ m (.inr (j,p))) ∧
    (windowBoxSize (J := J) S a L δ m (.inr (j,p)) : ℝ) ≤ C₁*L^(1+((S.card-1:ℕ):ℝ)*δ)
  smallSize : ∀ c, Sum.inl c ∈ windowBoxPositions S J a δ m →
    L^m ≤ (windowBoxSize S a L δ m (.inl c) : ℝ) ∧
      (windowBoxSize S a L δ m (.inl c) : ℝ) ≤ C₁*L^(1-3*δ/4)
  nearDeficient : ∀ i j p, i ≠ j → 0 < a j p →
    ∃ q : S, (windowBoxSize (J := J) S a L δ m (.inr (j,p))).factorization q.val + K < a i q
  smallDeficient : ∀ i c, Sum.inl c ∈ windowBoxPositions S J a δ m →
    ∃ q : S, (windowBoxSize S a L δ m (.inl c)).factorization q.val+K < a i q
  targetNotDivides : ∀ k ∈ windowBoxPositions S J a δ m, ∀ i,
    ¬ index S (a i) ∣ windowBoxSize S a L δ m k
  smallCover : ∀ r : ℕ, 0 < r → r.primeFactors ⊆ S → (r:ℝ) ≤ L^(1-δ) →
    ∃ c, Sum.inl c ∈ windowBoxPositions S J a δ m ∧
      r ∣ windowBoxSize S a L δ m (.inl c) ∧
      (windowBoxSize S a L δ m (.inl c) : ℝ) ≤ r*(C₁*L^(δ/4))
  exterior : ∀ r : ℕ, 0 < r → r.primeFactors ⊆ S →
    (∀ k ∈ windowBoxPositions S J a δ m, ¬ r ∣ windowBoxSize S a L δ m k) →
    L^(1-δ) < (r:ℝ) ∧ ∀ i, index S (a i) ∣ r ∨
      L^δ < ((r/r.gcd (index S (a i)) : ℕ) : ℝ)

/-- Construct the tagged catalogue from separated targets. The
positive exponent and its mesh precede the arbitrary height scale
and the requested fixed deficit. -/
theorem windowTaggedCover (S : Alphabet) (hs : PrimeSet S) (many : 2 ≤ S.card)
    (C η δmax : ℝ) (hC : 1 < C) (hη : 0 < η) (δmp : 0 < δmax) :
    ∃ (δ m C₁ : ℝ) (J : ℕ), 0 < δ ∧ δ ≤ δmax ∧ δ ≤ 1/2 ∧
      m = δ/(4*(S.card+1)) ∧ 0 < C₁ ∧
      ∀ K : ℕ, ∀ᶠ L : ℝ in atTop, ∀ (I : Type) [Fintype I] (a : I → S →₀ ℕ),
      (∀ j, L ≤ (index S (a j) : ℝ) ∧ (index S (a j) : ℝ) ≤ C*L) →
      (∀ i j, i ≠ j →
        η ≤ ‖(fun p : S => (a i p : ℝ)/Real.log L) - (fun p : S => (a j p : ℝ)/Real.log L)‖) →
      Nonempty (TaggedCoverAt S J a L δ m C₁ K) := by
  obtain ⟨σ,σp,foreign⟩ := windowForeignNearDeficient S hs C η hC hη
  let δ : ℝ := min (min δmax (1/2)) (σ*Real.log 2/2)
  have pl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have δp : 0 < δ := lt_min (lt_min δmp (by norm_num)) (by positivity)
  have δmax' : δ ≤ δmax := ((min_le_left _ _).trans (min_le_left _ _))
  have δhalf : δ ≤ (1/2:ℝ) := ((min_le_left _ _).trans (min_le_right _ _))
  have δcap : δ ≤ σ*Real.log 2 := (min_le_right _ _).trans (by nlinarith)
  let m := δ/(4*(S.card+1))
  have mp : 0 < m := by positivity
  have sm : (S.card:ℝ)*m ≤ δ/4 := by
    have hm : m*(4*(S.card+1)) = δ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨J,hJ⟩ := exists_nat_gt ((1-δ+m)/m)
  have room : 1-δ+m < (J:ℝ)*m := (div_lt_iff₀ mp).mp hJ
  let U := 1-δ+(S.card:ℝ)*m
  let W := ∑ p : S, Real.log p.val
  let D := Real.exp W
  let R := ∏ p : S, (p.val : ℝ)
  let C₁ := max D (C*R)
  have Dp : 0 < D := Real.exp_pos _
  have Cp : 0 < C₁ := Dp.trans_le (le_max_left _ _)
  let E := (((S.card-1:ℕ):ℝ)*δ)
  have Ep : 0 < E := mul_pos
    (by exact_mod_cast (show 0 < S.card-1 by omega)) δp
  have big := (tendsto_rpow_atTop Ep).eventually_gt_atTop (C*(∑ p : S, (p.val:ℝ)))
  refine ⟨δ,m,C₁,J,δp,δmax',δhalf,rfl,Cp,fun K => ?_⟩
  filter_upwards [foreign K,windowSmallBoxDeficient S hs (δ/2) D (by positivity) Dp K,
    eventually_gt_atTop (1:ℝ), big] with L foreignDef smallDef large nearBig
  intro I _ a band sep
  have Lp := zero_lt_one.trans large
  let B := windowBoxSize S (J := J) a L δ m
  let pos := windowBoxPositions S J a δ m
  have pspec := windowPadding_spec S hs L δ σ large δp σp.le δcap
  have padFloor (p : S) : ⌊L^δ⌋₊ < p.val^(windowPadding S L δ p+1) := by
    have h := (Nat.floor_le (Real.rpow_nonneg Lp.le _)).trans_lt (pspec p).2.2
    exact_mod_cast h
  have smallLog (c : S → Fin J) (hc : Sum.inl c ∈ pos) :
      (index S (smallWindowExponents S L m (fun p => (c p).val)) : ℝ) ≤ D*L^(1-3*δ/4) := by
    have c0 : c ∈ smallWindowCells S J m U := by simpa [pos,windowBoxPositions,U] using hc
    have cSum := (mem_filter.mp c0).2.2
    have logs := (smallWindowBox_logBounds S hs L m large mp (fun p => (c p).val)).2
    have linear : U ≤ 1-3*δ/4 := by dsimp only [U]; linarith
    have logCap : Real.log (index S (smallWindowExponents S L m (fun p => (c p).val))) ≤
        (1-3*δ/4)*Real.log L+W := logs.trans
      (add_le_add_left (mul_le_mul_of_nonneg_right (cSum.trans linear) (Real.log_pos large).le) W)
    have ht := Real.exp_le_exp.mpr logCap
    rw [Real.exp_log (by exact_mod_cast indexPos hs (smallWindowExponents S L m (fun p => (c p).val))),
      Real.exp_add, mul_comm, mul_comm (1-3*δ/4),← Real.rpow_def_of_pos Lp] at ht
    exact ht
  have smallHigh (c : S → Fin J) (hc : Sum.inl c ∈ pos) : L^m ≤ (B (.inl c):ℝ) := by
    have c0 : c ∈ smallWindowCells S J m U := by simpa [pos,windowBoxPositions,U] using hc
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have main : m ≤ ∑ q : S, ((c q).val:ℝ)*m := by
      have u : (1:ℝ) ≤ ((c (⟨p,hp⟩ : S)).val:ℝ) := by exact_mod_cast (mem_filter.mp c0).2.1 ⟨p,hp⟩
      exact (by simpa using mul_le_mul_of_nonneg_right u mp.le :
        m ≤ ((c (⟨p,hp⟩ : S)).val:ℝ)*m).trans
          (single_le_sum (f := fun q : S => ((c q).val:ℝ)*m)
            (fun q _ => mul_nonneg (Nat.cast_nonneg _) mp.le) (mem_univ (⟨p,hp⟩ : S)))
    rw [Real.rpow_def_of_pos Lp,mul_comm (Real.log L)]
    have low := (mul_le_mul_of_nonneg_right main (Real.log_pos large).le).trans
      (smallWindowBox_logBounds S hs L m large mp (fun p => (c p).val)).1
    have h := Real.exp_le_exp.mpr low
    rw [Real.exp_log (by exact_mod_cast indexPos hs (smallWindowExponents S L m (fun p => (c p).val)))] at h
    exact h
  have sizeNear (j p) (ap : 0 < a j p) :
      (∀ i, (index S (a i) : ℝ) < B (.inr (j,p))) ∧
      (B (.inr (j,p)) : ℝ) ≤ C₁*L^(1+E) := by
    have ⟨lo,hi⟩ := windowNearBox_powerBounds S hs L δ large δp (a j) p ap
    have pp : 0 < (p.val:ℝ) := by exact_mod_cast (hs p p.property).pos
    have bound : C*(p.val:ℝ) < L^E :=
      (mul_le_mul_of_nonneg_left (single_le_sum (fun q _ => Nat.cast_nonneg _) (mem_univ p))
        (zero_lt_one.trans hC).le).trans_lt nearBig
    constructor
    · intro i
      have h := (lt_div_iff₀ pp).mpr (show (C*L)*(p.val:ℝ) < L * L^E by
        simpa only [mul_assoc,mul_comm C L] using mul_lt_mul_of_pos_left bound Lp)
      have hd : L*L^E/(p.val:ℝ) ≤ ((index S (a j) : ℝ)/(p.val:ℝ))*L^E := by
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (band j).1 pp.le)
          (Real.rpow_nonneg Lp.le _)
      exact (band i).2.trans_lt (h.trans_le (hd.trans lo))
    · have h := mul_le_mul_of_nonneg_right (band j).2 (show 0 ≤ R*L^E by positivity)
      change (B (.inr (j,p)) : ℝ) ≤ _
      calc
        _ ≤ _ := hi.trans h
        _ = (C*R)*L^(1+E) := by rw [Real.rpow_add Lp,Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg Lp.le _)
  have smallDef' (i c) (hc : Sum.inl c ∈ pos) :
      ∃ q : S, (B (.inl c)).factorization q.val+K < a i q := by
    apply smallDef (a i) _ (band i).1
    exact (smallLog c hc).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le large.le (by linarith)) Dp.le)
  have nearDef' (i j p) (ne : i ≠ j) (ap : 0 < a j p) :
      ∃ q : S, (B (.inr (j,p))).factorization q.val+K < a i q :=
    foreignDef (a i) (a j) (band i).1 (band j).2 (sep i j ne)
      p (windowPadding S L δ) (fun q => (pspec q).2.1)
  have scov (r : ℕ) (rp : 0 < r) (smooth : r.primeFactors ⊆ S) (low : (r:ℝ) ≤ L^(1-δ)) :
      ∃ c, Sum.inl c ∈ pos ∧ r ∣ B (.inl c) ∧ (B (.inl c) : ℝ) ≤ r*(C₁*L^(δ/4)) := by
    obtain ⟨b,hb⟩ := indexCovers hs rp smooth
    have logr : Real.log (index S b) ≤ (1-δ)*Real.log L := by
      rw [← Real.log_rpow Lp,hb]
      exact Real.log_le_log (by exact_mod_cast rp) low
    obtain ⟨c,hc,_,div,ratio⟩ := smallWindowCell_coverWithRatio S hs L m (1-δ) J large mp room b logr
    have mem : Sum.inl c ∈ pos := by simp [pos,windowBoxPositions,hc]
    refine ⟨c,mem,by simpa [B,windowBoxSize,hb] using div,?_⟩
    rw [hb] at ratio
    change (index S _ : ℝ) ≤ _
    exact ratio.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (le_max_left D _) (Real.rpow_le_rpow_of_exponent_le large.le sm)
        (Real.rpow_nonneg Lp.le _) Cp.le) (Nat.cast_nonneg _))
  refine ⟨⟨?_,?_,fun p => (pspec p).1,padFloor,sizeNear,?_,nearDef',smallDef',?_,scov,?_⟩⟩
  · intro k _
    cases k with
    | inl c => exact indexPos hs _
    | inr j => exact nearWindowBox_pos S hs _ _ _
  · intro k _
    cases k <;> exact smoothIndexPrimeFactors S hs _
  · intro c hc
    exact ⟨smallHigh c hc,(smallLog c hc).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg Lp.le _))⟩
  · intro k hk i div
    cases k with
    | inl c =>
      obtain ⟨p,hp⟩ := smallDef' i c hk
      have h := (Nat.factorization_le_iff_dvd (indexPos hs (a i)).ne' (indexPos hs _).ne').mpr div p.val
      rw [indexFactor hs] at h
      change a i p ≤ (B (.inl c)).factorization p.val at h
      omega
    | inr j =>
      have mem : j ∈ (univ : Finset (I × S)).filter (fun j => 0 < a j.1 j.2) := by
        simpa [pos,windowBoxPositions] using hk
      have jp := (mem_filter.mp mem).2
      have h := (Nat.factorization_le_iff_dvd (indexPos hs (a i)).ne'
        (nearWindowBox_pos S hs (a j.1) j.2 (windowPadding S L δ)).ne').mpr div
      by_cases eq : i = j.1
      · have hb := h j.2.val
        subst i
        rw [indexFactor hs,nearWindowBox_factorization S hs (a j.1) j.2 j.2,if_pos rfl] at hb
        omega
      · obtain ⟨p,hp⟩ := nearDef' i j.1 j.2 eq jp
        have hb := h p.val
        rw [indexFactor hs] at hb
        change a i p ≤ (B (.inr (j.1,j.2))).factorization p.val at hb
        omega
  · intro r rp smooth outside
    constructor
    · by_contra! no
      obtain ⟨c,mem,div,_⟩ := scov r rp smooth no
      exact outside _ mem div
    · intro i
      by_contra no
      push Not at no
      have b : r/r.gcd (index S (a i)) ≤ ⌊L^δ⌋₊ := Nat.le_floor no.2
      obtain ⟨p,hp,div⟩ := nearWindowBox_covers S hs (a i) (windowPadding S L δ) r
        ⌊L^δ⌋₊ rp smooth padFloor b no.1
      exact outside (.inr (i,p)) (by simp [windowBoxPositions,hp]) div

end ArticleI.Manuscript
