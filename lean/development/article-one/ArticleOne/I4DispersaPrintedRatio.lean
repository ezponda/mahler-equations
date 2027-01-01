import ArticleOne.I4DispersaUniform

noncomputable section
namespace I4Dispersa
open ArticleI Finset Filter Real
open scoped Classical

variable {S : Alphabet} {H m b p C p₀ : ℕ} {M δ η A X : ℝ}

/-- The window seen by the contact proof includes index `⌊exp L⌋`.
    The same indexing is used to count Taylor coefficients here. -/
def ratioBand {k ι : Type} [Field k] (F : ι → MvPowerSeries S k)
    (U : ℝ) (lin : (ι → k) →ₗ[k] k) (N : ℕ) (u v : ℝ) : Finset (Fin N) :=
  (omegaSet F U lin N).filter (fun i => u ≤ log i.val ∧ log i.val ≤ v)

/-- The printed proportion, for all closed intervals of the stated width. -/
def PrintedRatio {k ι : Type} [Field k] (F : ι → MvPowerSeries S k)
    (H m : ℕ) (δ η : ℝ) : Prop :=
  let U := lowerCut H m
  let N := ⌊exp (upperCut H m δ)⌋₊+1
  ∀ (lin : (ι → k) →ₗ[k] k), lin ≠ 0 →
    (omegaSet F U lin N).Nonempty ∧
    ∀ u v : ℝ, v-u ≤ (m : ℝ)^(1/5 : ℝ) →
      ((ratioBand F U lin N u v).card : ℝ) / (omegaSet F U lin N).card ≤
        (m : ℝ)^(-δ/2+η)

/-- The same bound for any subinterval with either choice of endpoints. -/
theorem PrintedRatio.subset_bound {k ι : Type} [Field k]
    {F : ι → MvPowerSeries S k} (h : PrintedRatio F H m δ η)
    (lin : (ι → k) →ₗ[k] k) (ne : lin ≠ 0) {u v : ℝ} (width : v-u ≤ (m : ℝ)^(1/5 : ℝ))
    {B : Finset (Fin (⌊exp (upperCut H m δ)⌋₊+1))}
    (sub : B ⊆ ratioBand F (lowerCut H m) lin (⌊exp (upperCut H m δ)⌋₊+1) u v) :
    (B.card : ℝ) / (omegaSet F (lowerCut H m) lin (⌊exp (upperCut H m δ)⌋₊+1)).card ≤
      (m : ℝ)^(-δ/2+η) := by
  have count : (B.card : ℝ) ≤ _ := Nat.cast_le.mpr (card_le_card sub)
  exact (div_le_div_of_nonneg_right count (Nat.cast_nonneg _)).trans ((h lin ne).2 u v width)

/-- A longer partition of the same window. We reuse the power chosen by
    `parameters`, with its two bounding inequalities for the printed power. -/
private theorem Ready.scaleForPrintedRatio (h : Ready S H m b p C M δ)
    (hs : PrimeSet S) (hp : p.Prime) (hd : 0 ≤ δ)
    (small : δ*((C : ℝ)+1) ≤ 1/5) (hM : 0 ≤ M) (mp : ∀ i, log (primes S i) ≤ M)
    (J : ℕ) (jpos : 0 < J) (cost : 2*(J*((S.card : ℝ)*b*M)) ≤ (m : ℝ)^(δ/2)) :
    let U := lowerCut H m
    let L := upperCut H m δ
    let N := ⌊exp L⌋₊+1
    ∃ n : ℕ, Nonempty (Scale S N p n b J U L) ∧
      let q := (↑(p^n : ℕ) : ℝ)
      let T := L/q
      L ≤ q*T ∧ (m : ℝ)^(1/5 : ℝ) < q*(1/T^C) ∧
      ∀ a z, weight (primes S) a ≤ T → weight (primes S) z ≤ T → a ≠ z →
        1/T^C ≤ |weight (primes S) a - weight (primes S) z| := by
  let U := lowerCut H m
  let L := upperCut H m δ
  let N := ⌊exp L⌋₊+1
  have limits := h.limits
  have mp0 : 0 < (m : ℝ) := zero_lt_one.trans_le limits.hm
  have lp : 0 < L := (Real.rpow_pos_of_pos mp0 _).trans_le limits.scale
  have up : 0 < U := by linarith [limits.half]
  obtain ⟨n,num,_,_,_,_,qlo,qhi⟩ :=
    parameters hs hp hp.pos limits.hh limits.hm hd small hM mp h.sm h.large h.db h.prime
      limits.scale limits.upper rfl rfl limits.half limits.starBound
  let q : ℝ := ↑(p^n : ℕ)
  let T : ℝ := L/q
  have qp : 0 < q := by
    unfold q
    exact_mod_cast pow_pos hp.pos n
  have rp : 0 < (m : ℝ)^δ := Real.rpow_pos_of_pos mp0 _
  have bound : 2*((S.card : ℝ)*M) ≤ (m : ℝ)^δ := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le limits.hm (by linarith : δ/8 ≤ δ))
    nlinarith only [h.sm,show 0 ≤ (S.card : ℝ)*M by positivity]
  have start : (S.card : ℝ)*q*M ≤ U := by
    apply le_of_mul_le_mul_right _ rp
    calc
      _ = ((S.card : ℝ)*M)*(q*(m : ℝ)^δ) := by ring
      _ ≤ ((S.card : ℝ)*M)*L := mul_le_mul_of_nonneg_left qlo (by positivity)
      _ ≤ ((S.card : ℝ)*M)*(2*U) := mul_le_mul_of_nonneg_left limits.half (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc,mul_comm (S.card*M) 2,mul_comm U]
        exact mul_le_mul_of_nonneg_right bound up.le
  have low : (S.card : ℝ)*b*M < U := by
    have le : 0 ≤ (S.card : ℝ)*M := by positivity
    rcases le.eq_or_lt with zero | pos
    · rw [show (S.card : ℝ)*b*M = b*((S.card : ℝ)*M) by ring, ← zero, mul_zero]
      exact up
    · have lt : (b : ℝ) < q := by
        unfold q
        exact_mod_cast num.hb
      calc
        _ = ((S.card : ℝ)*M)*b := by ring
        _ < ((S.card : ℝ)*M)*q := mul_lt_mul_of_pos_left lt pos
        _ ≤ _ := by convert start using 1; ring
  have window := windowRate limits.hm limits.upper (h := log H) rfl rfl
  have length : U + q*(J*((S.card : ℝ)*b*M)) ≤ L := by
    apply le_of_sub_nonneg
    have win : 0 ≤ L-U := by
      change 0 ≤ (log H + (m : ℝ)^(1/2-δ/2)) - (log H - (m : ℝ)^(1/10 : ℝ))
      linarith only [Real.rpow_pos_of_pos mp0 (1/2-δ/2), Real.rpow_pos_of_pos mp0 (1/10 : ℝ)]
    have cap : (q*(J*((S.card : ℝ)*b*M)))*((m : ℝ)^δ) ≤ (L-U)*((m : ℝ)^δ) := by
      calc
        _ = (q*(m : ℝ)^δ)*(J*((S.card : ℝ)*b*M)) := by ring
        _ ≤ L*(J*((S.card : ℝ)*b*M)) := mul_le_mul_of_nonneg_right qlo (by positivity)
        _ ≤ (2*(L-U)*(m : ℝ)^(δ/2))*(J*((S.card : ℝ)*b*M)) :=
          mul_le_mul_of_nonneg_right window (by positivity)
        _ = ((L-U)*(m : ℝ)^(δ/2))*(2*(J*((S.card : ℝ)*b*M))) := by ring
        _ ≤ ((L-U)*(m : ℝ)^(δ/2))*(m : ℝ)^(δ/2) := mul_le_mul_of_nonneg_left cost (by positivity)
        _ = _ := by rw [mul_assoc,← Real.rpow_add mp0]; ring_nf
    linarith only [le_of_mul_le_mul_right cap rp]
  have cover : L ≤ q*T := by rw [show T = L/q from rfl, mul_div_cancel₀ _ qp.ne']
  have gap := powerWidth qp lp (mul_pos rp (by exact_mod_cast hp.pos)) qhi
    (gapRate limits.hm hd small h.prime limits.scale)
  have lowT : (m : ℝ)^δ ≤ T := (le_div_iff₀ qp).mpr (by simpa only [mul_comm] using qlo)
  exact ⟨n,⟨⟨hs,hp.pos,cutoffFloor L,num.hb,jpos,M,hM,mp,low,start,length⟩⟩,
    cover,gap,fun a z ha hz ne => (h.gaps T lowT a z ha hz).1 ne⟩

/-- Apply `Scale.transfer` to the actual filtered support. Only its packing
    multiplicity is strengthened; all section and gap arguments are reused. -/
theorem Ready.printedRatio {k ι : Type} [Field k] [ExpChar k p]
    (h : Ready S H m b p C M δ) (hs : PrimeSet S) (hp : p.Prime) (hd : 0 ≤ δ)
    (small : δ*((C : ℝ)+1) ≤ 1/5) (hM : 0 ≤ M) (mp : ∀ i, log (primes S i) ≤ M)
    (J : ℕ) (jpos : 0 < J) (cost : 2*(J*((S.card : ℝ)*b*M)) ≤ (m : ℝ)^(δ/2))
    (rate : (m : ℝ)^(δ/2-η) ≤ J)
    {F : ι → MvPowerSeries S k} (r : Reduced F b) : PrintedRatio F H m δ η := by
  let U := lowerCut H m
  let L := upperCut H m δ
  let N := ⌊exp L⌋₊+1
  obtain ⟨n,⟨s⟩,cover,width,gaps⟩ := h.scaleForPrintedRatio hs hp hd small hM mp J jpos cost
  have mpos : 0 < (m : ℝ) := zero_lt_one.trans_le h.limits.hm
  intro lin ne
  obtain ⟨i,hi⟩ := detects s r lin ne
  have nz : (omegaSet F U lin N).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  refine ⟨nz,fun u v len => ?_⟩
  let B := ratioBand F U lin N u v
  have cnt := I4Dispersa.transfer s r lin B (filter_subset _ _) (len.trans_lt width) cover gaps
    (fun i hi => (mem_filter.mp hi).2)
  have dp : 0 < ((omegaSet F U lin N).card : ℝ) := by exact_mod_cast nz.card_pos
  have realCnt : (J : ℝ)*B.card ≤ (omegaSet F U lin N).card := by exact_mod_cast cnt
  have mul : (m : ℝ)^(δ/2-η) * B.card ≤ (omegaSet F U lin N).card :=
    (mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg _)).trans realCnt
  change (B.card : ℝ) / (omegaSet F U lin N).card ≤ _
  rw [div_le_iff₀ dp,show -δ/2+η = -(δ/2-η) by ring,Real.rpow_neg mpos.le,
    inv_mul_eq_div,le_div_iff₀ (Real.rpow_pos_of_pos mpos _),mul_comm]
  exact mul

/-- The ceiling of `m^(δ/2-min(η,δ/4))` windows fits eventually, using only
    the existing subpower bound for the coordinate degree. -/
private theorem Scheme.eventualRatioCount (s : Scheme S p₀) (hδ : 0 < δ) (hη : 0 < η)
    (hM : 0 ≤ M) (b : ℕ → ℕ) (db : Subpower s.m b) :
    ∀ᶠ H in atTop, ∃ J : ℕ, 0 < J ∧ ((s.m H : ℝ)^(δ/2-η) ≤ J) ∧
      2*(J*((S.card : ℝ)*(b H)*M)) ≤ (s.m H : ℝ)^(δ/2) := by
  let e := min η (δ/4)
  have epos : 0 < e := lt_min hη (by positivity)
  have ele : e ≤ δ/4 := min_le_right _ _
  have ee : e ≤ η := min_le_left _ _
  have half : 0 < e/2 := by positivity
  filter_upwards [db (e/2) half,
    ((tendsto_rpow_atTop half).comp s.grow).eventually (eventually_ge_atTop (4*S.card*M)),
    s.grow.eventually (eventually_ge_atTop (1:ℝ))] with H hb hc hm
  let m := (s.m H : ℝ)
  let y := m^(δ/2-e)
  let J := ⌈y⌉₊
  have mp : 0 < m := zero_lt_one.trans_le hm
  have hy : 1 ≤ y := Real.one_le_rpow hm (by linarith)
  have top : (J : ℝ) ≤ 2*y := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hy)
    change (J : ℝ) < y+1 at this
    linarith
  refine ⟨J,Nat.ceil_pos.mpr (zero_lt_one.trans_le hy),?_,?_⟩
  · exact (Real.rpow_le_rpow_of_exponent_le hm (by linarith)).trans (Nat.le_ceil y)
  · calc
      _ ≤ 2*((2*y)*((S.card : ℝ)*(b H)*M)) := by gcongr
      _ = y*((b H)*(4*S.card*M)) := by ring
      _ ≤ y*(m^(e/2)*m^(e/2)) := by
        gcongr
        exact hc
      _ = _ := by
        unfold y
        rw [← Real.rpow_add mp,← Real.rpow_add mp,
          show (δ/2-e)+(e/2+e/2) = δ/2 by ring]

/-- Uniform in the residue field, reduced fractions and linear forms,
    for the existing scheme (m(H)). The logarithmic gap input is explicit. -/
theorem Scheme.eventualPrintedRatio (s : Scheme S p₀) (hs : PrimeSet S)
    (logs : LinearLogs S A X) (ha : 0 ≤ A) (hc : 2*A ≤ C)
    (hM : 0 ≤ M) (mp : ∀ i, log (primes S i) ≤ M) (hd : 0 < δ)
    (small : δ*((C : ℝ)+2) ≤ 1/5)
    (b p : ℕ → ℕ) (db : Subpower s.m b) (pr : Subpower s.m p)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ H in atTop, ∀ {k ι : Type} [Field k] [ExpChar k (p H)],
      (p H).Prime → ∀ {F : ι → MvPowerSeries S k}, Reduced F (b H) →
      PrintedRatio F H (s.m H) δ η := by
  filter_upwards [s.ready hs logs ha hc M hd b p db pr,
    s.eventualRatioCount hd hη hM b db] with H h cost
  intro k ι _ _ hp F r
  obtain ⟨J,jp,big,c⟩ := cost
  exact h.printedRatio hs hp hd.le (by push_cast; linarith) hM mp J jp c big r

end I4Dispersa
