import ArticleOne.I4BaseContact
import ArticleOne.I4DispersaReady
import ArticleOne.I4DispersaLogGap
import ArticleOne.I4DispersaOrderResult

/-!
# Article I, Lemma 14.3 (`sp:contact`): contact for sections of a sparse series

* `PowerGap S C Y`: the estimate (sp:gap) for `T ≥ Y`, with the constant `C`.
* `sectionOf`, `tailSeries`: the residue sections `C_j` and the truncated series `g_j`.
* `ContactStatement hs C`: the printed lemma, for every nonzero `P ∈ ℂ[z, Y_1, …, Y_R]`; `C` is the constant of
  (sp:gap), fixed before `δ` as in the paper. The sections are given; the threshold for `H` serves all of them.
* `lemma_14_3_of_gap`: the lemma for every constant `C` that satisfies (sp:gap). No external input.
* `lemma_14_3_of_logs`: with the constant `C` obtained from a lower bound for linear forms in logarithms.
The lemma with input (b) as printed as its only hypothesis, and with input (b) supplied, is in
`CandidateI.Sections.ContactPrintedInputs`.

The auxiliary prime `ℓ` and the residue field of the printed proof are chosen inside the proof
(`I4Base.Reduction.minorPrime`); the statement does not mention them.
-/

set_option autoImplicit false

namespace CandidateI.Sections
noncomputable section
open ArticleI ArticleI.Manuscript I4Dispersa Finset Real Filter MvPowerSeries NumberField
open I4Base.Moduli hiding cost costPos size
open I4Base.Norm I4Base.Reduction
open scoped Classical

variable {S : Alphabet}

/-! ### The objects of the statement -/

/-- The part of `B` with `s(a) ≡ r mod m`. -/
def sectionOf {E : Type} [Field E] (m : ℕ) (B : MvPowerSeries S E) (r : ZMod m) : MvPowerSeries S E :=
  fun a => if (index S a : ZMod m) = r then coeff a B else 0

/-- `∑_{log s(a) ≥ U} [X^a]C z^{s(a)}`, with coefficients in `ℂ` through `τ`; `operatorTerms hs n` is the finite
set of the `a ∈ ℕ^S` with `s(a) ≤ n`. -/
def tailSeries {E : Type} [Field E] (hs : PrimeSet S) (U : ℝ) (τ : E →+* ℂ) (C : MvPowerSeries S E) :
    PowerSeries ℂ :=
  PowerSeries.mk fun n => ∑ a ∈ operatorTerms hs n with index S a = n ∧ U ≤ log n, τ (coeff a C)

theorem tailSeries_eq {E ι : Type} [Field E] (hs : PrimeSet S) (U : ℝ) (τ : E →+* ℂ)
    (C : ι → MvPowerSeries S E) (j : ι) : tailSeries hs U τ (C j) = genuine C U τ j := by
  refine PowerSeries.ext fun n => ?_
  rw [tailSeries, genuine, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  by_cases h : ∃ a, index S a = n ∧ U ≤ weight (primes S) a
  · obtain ⟨a, rfl, ha⟩ := h
    rw [cut_at hs C a ha, Finset.sum_eq_single a]
    · intro b hb ne
      exact absurd (indexInj hs (mem_filter.1 hb).2.1) ne
    · intro no
      refine absurd (mem_filter.2 ⟨(operatorTerms_mem hs _ a).2 le_rfl, rfl, ?_⟩) no
      rwa [logIndex hs]
  · rw [cut, ite_eq_right h, Pi.zero_apply, map_zero]
    refine Finset.sum_eq_zero fun a ha => absurd ⟨a, (mem_filter.1 ha).2.1, ?_⟩ h
    rw [← logIndex hs, (mem_filter.1 ha).2.1]
    exact (mem_filter.1 ha).2.2

/-! ### The moduli and the gap -/

theorem scheme_of {p₀ : ℕ} {m : ℕ → ℕ}
    (hm : ∀ᶠ H : ℕ in atTop, (log H) ^ 2 ≤ m H ∧ (m H : ℝ) < p₀ * (log H) ^ 2 ∧
      ∀ q ∈ S, Nat.Coprime q (m H))
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
      (Monoid.exponent (ZMod (m H))ˣ : ℝ) ≤ (m H : ℝ) ^ ε) :
    ∃ s : Scheme S p₀, s.m = m := by
  have grow : Tendsto (fun H => (m H : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ inputTop
    filter_upwards [hm] with H h
    exact h.1
  have good (ε : ℝ) (e : 0 < ε) : ∀ᶠ H in atTop, Good S p₀ (input H) ε (m H) := by
    filter_upwards [hm, hb ε e, grow.eventually (eventually_gt_atTop 0)] with H h b pos
    have p : 0 < m H := by exact_mod_cast pos
    exact ⟨p, h.1, h.2.1, h.2.2, periodPos p, b, residues p h.2.2⟩
  refine ⟨⟨m, good, grow, Metric.tendsto_nhds.mpr ?_⟩, rfl⟩
  intro ε e
  filter_upwards [good (ε / 2) (half_pos e), grow.eventually (eventually_gt_atTop (1 : ℝ))] with H t l
  have b : 0 ≤ ratio (m H) :=
    div_nonneg (log_nonneg (by exact_mod_cast t.period_pos)) (log_pos l).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg b]
  exact ((ratio_le l _).mpr t.small).trans_lt (half_lt_self e)

/-- The estimate (sp:gap): distinct `x, y ∈ M_S` with `x, y ≤ exp T` satisfy `|log(x/y)| ≥ T^{-C}` and
`|x - y| ≥ max(x, y) T^{-C}`, for all `T ≥ Y`. -/
def PowerGap (S : Alphabet) (C : ℕ) (Y : ℝ) : Prop :=
  ∀ T : ℝ, Y ≤ T → ∀ x y : ℕ, Smooth S x → Smooth S y → x ≠ y → (x : ℝ) ≤ exp T → (y : ℝ) ≤ exp T →
    (T ^ C)⁻¹ ≤ |log ((x : ℝ) / y)| ∧ max (x : ℝ) y * (T ^ C)⁻¹ ≤ |(x : ℝ) - y|

/-- (sp:gap) in the notation of the stable development. -/
theorem powerGap_iff (hs : PrimeSet S) {C : ℕ} {Y : ℝ} : PowerGap S C Y ↔ SmoothGaps S C Y := by
  have pos (a : S →₀ ℕ) : (0 : ℝ) < index S a := by exact_mod_cast indexPos hs a
  have le (a : S →₀ ℕ) (T : ℝ) : weight (primes S) a ≤ T ↔ (index S a : ℝ) ≤ exp T := by
    rw [← logIndex hs, log_le_iff_le_exp (pos a)]
  constructor
  · intro gap T hT a z ha hz
    rw [le] at ha hz
    constructor
    · intro ne
      have h := (gap T hT _ _ ⟨a, rfl⟩ ⟨z, rfl⟩ (fun e => ne (indexInj hs e)) ha hz).1
      rwa [log_div (pos a).ne' (pos z).ne', logIndex hs, logIndex hs, ← one_div] at h
    · intro lt
      have lt' : (index S z : ℝ) < index S a := by exact_mod_cast lt
      have h := (gap T hT _ _ ⟨a, rfl⟩ ⟨z, rfl⟩ lt.ne' ha hz).2
      rwa [max_eq_left lt'.le, abs_of_pos (sub_pos.2 lt'), ← div_eq_mul_inv] at h
  · rintro gap T hT _ _ ⟨a, rfl⟩ ⟨z, rfl⟩ ne ha hz
    rw [← le] at ha hz
    refine ⟨?_, ?_⟩
    · have h := (gap T hT a z ha hz).1 fun e => ne (congrArg (index S) e)
      rwa [log_div (pos a).ne' (pos z).ne', logIndex hs, logIndex hs, ← one_div]
    · rcases lt_or_gt_of_ne ne with lt | lt
      · have lt' : (index S a : ℝ) < index S z := by exact_mod_cast lt
        have h := (gap T hT z a hz ha).2 lt
        rwa [max_eq_right lt'.le, abs_sub_comm, abs_of_pos (sub_pos.2 lt'), ← div_eq_mul_inv]
      · have lt' : (index S z : ℝ) < index S a := by exact_mod_cast lt
        have h := (gap T hT a z ha hz).2 lt
        rwa [max_eq_left lt'.le, abs_of_pos (sub_pos.2 lt'), ← div_eq_mul_inv]

theorem ready_of_gap {p₀ : ℕ} (s : Scheme S p₀) {C : ℕ} {Y δ : ℝ} (M : ℝ) (gaps : SmoothGaps S C Y)
    (hd : 0 < δ) {b p : ℕ → ℕ} (db : Subpower s.m b) (pr : Subpower s.m p) :
    ∀ᶠ H in atTop, Ready S H (s.m H) (b H) (p H) C M δ := by
  have he : 0 < δ / 8 := by positivity
  have pos : 0 < (S.card : ℝ) + 1 := by positivity
  have grow := (tendsto_rpow_atTop he).comp s.grow
  filter_upwards [s.limits C hd, db _ he, pr _ he,
    grow.eventually (eventually_ge_atTop (14 * S.card * M)),
    grow.eventually (eventually_ge_atTop 16),
    ((tendsto_rpow_atTop hd).comp s.grow).eventually (eventually_ge_atTop Y),
    s.residues (δ / 8 / (S.card + 1)) (div_pos he pos)] with H l x y sm big threshold res
  obtain ⟨pow, T, bound, all⟩ := res
  refine ⟨l, sm, big, x, y, fun T hT => gaps T (le_trans threshold hT), pow, T, bound.trans ?_, all⟩
  apply Real.rpow_le_rpow_of_exponent_le l.hm
  rw [div_mul_eq_mul_div, div_le_iff₀ pos]
  nlinarith

/-! ### Section columns -/

section Columns
variable {E ι : Type} [Field E] [Fintype ι]

/-- Columns with a nonsingular minor in the rows `b < |a| ≤ 2b`. -/
structure Columns (B : ι → MvPowerSeries S E) (m b N : ℕ) where
  R : ℕ
  src : Fin R → ι
  res : Fin R → ZMod m
  row : Fin R → (S →₀ ℕ)
  band : ∀ j, b < size (row j) ∧ size (row j) ≤ 2 * b
  count : R ≤ N
  det : (minor (sections m res (B ∘ src)) row).det ≠ 0

/-- Independent sections have a nonsingular minor, and their number is at most `t b^{|S|}`. -/
theorem columns_of_independent {p₀ m d : ℕ} {M ε : ℝ} (g : Good S p₀ M ε m) (B : ι → MvPowerSeries S E)
    (D : MvPolynomial S E) (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (h : ∀ i, ∃ N : MvPolynomial S E, N.totalDegree ≤ d ∧ (D : MvPowerSeries S E) * B i = N)
    {R : ℕ} (src : Fin R → ι) (res : Fin R → ZMod m)
    (ind : IndependentClasses (sections m res (B ∘ src))) :
    ∃ x : Columns B m (I4Dispersa.cost S m d) (Fintype.card ι * period m ^ S.card),
      ∃ e : x.R = R, src = x.src ∘ Fin.cast e.symm ∧ res = x.res ∘ Fin.cast e.symm := by
  let _ : NeZero (period m) := ⟨g.period_pos.ne'⟩
  obtain ⟨_, _, one, db, _, -⟩ := atScale g D hd dd B h
  have nz : den (period m) D ≠ 0 := by
    intro z
    change (den (period m) D).coeff 0 = 1 at one
    simp [z] at one
  have cn (j : Fin R) : ∃ A : MvPolynomial S E, A.totalDegree ≤ I4Dispersa.cost S m d ∧
      (den (period m) D : MvPowerSeries S E) * sections m res (B ∘ src) j = A := by
    obtain ⟨N, dn, e⟩ := h (src j)
    obtain ⟨le, eq⟩ := sectionNum g D N dd dn _ e (res j)
    exact ⟨_, le.trans (Nat.mul_le_mul_left _ (le_max_right 1 d)), eq⟩
  have li : LinearIndependent E fun j =>
      testcol (I4Dispersa.cost S m d) (sections m res (B ∘ src) j) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨G, -, eq⟩ := remainder (den (period m) D) nz db 0 (sections m res (B ∘ src)) c
      ⟨0, by simp, by simp⟩ cn (hc.trans (funext fun i => (map_zero (coeff i.val)).symm))
    refine ind c (-G) ?_
    have neg : ((-G : MvPolynomial S E) : MvPowerSeries S E) = -(G : MvPowerSeries S E) := by
      rw [eq_neg_iff_add_eq_zero, ← MvPolynomial.coe_add, neg_add_cancel, MvPolynomial.coe_zero]
    rw [neg]
    exact eq_neg_of_add_eq_zero_left eq.symm
  obtain ⟨a, -, det⟩ := squareRows _ li
  have count : R ≤ Fintype.card ι * period m ^ S.card := by
    obtain ⟨T, card, all⟩ := g.residues
    have occ (j : Fin R) : res j ∈ T := by
      by_contra no
      have z : sections m res (B ∘ src) j = 0 := by
        refine MvPowerSeries.ext fun a => ?_
        change (if (index S a : ZMod m) = res j then coeff a (B (src j)) else 0) = 0
        refine ite_eq_right fun e : (index S a : ZMod m) = res j => no ?_
        rw [← e]
        exact all a
      have t := ind (Pi.single j 1) 0 (by
        rw [Finset.sum_eq_single j (fun i _ ne => by rw [Pi.single_eq_of_ne ne, zero_smul])
          (fun no => absurd (mem_univ j) no), z, smul_zero, MvPolynomial.coe_zero]) j
      rw [Pi.single_eq_same] at t
      exact one_ne_zero t
    have inj : Function.Injective fun j => ((src j, ⟨res j, occ j⟩) : ι × T) := by
      intro i j e
      by_contra ne
      have e1 : src i = src j := congrArg Prod.fst e
      have e2 : res i = res j := congrArg (fun x : ι × T => x.2.val) e
      have same : sections m res (B ∘ src) i = sections m res (B ∘ src) j := by
        change part _ (res i) (B (src i)) = part _ (res j) (B (src j))
        rw [e1, e2]
      have t := ind (fun k => if k = i then 1 else if k = j then -1 else 0) 0 (by
        rw [Finset.sum_eq_add i j ne (fun k _ hk => by
          rw [ite_eq_right hk.1, ite_eq_right hk.2, zero_smul]) (fun no => absurd (mem_univ i) no)
          (fun no => absurd (mem_univ j) no), ite_eq_left rfl, ite_eq_right (Ne.symm ne),
          ite_eq_left rfl, same, one_smul, neg_smul, one_smul, add_neg_cancel, MvPolynomial.coe_zero]) i
      rw [ite_eq_left rfl] at t
      exact one_ne_zero t
    have le := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at le
    exact le.trans (Nat.mul_le_mul_left _ card)
  exact ⟨⟨R, src, res, fun i => (a i).val, fun i => (memBand _).1 (a i).property, count, det⟩, rfl, rfl, rfl⟩

omit [Fintype ι] in
theorem minor_map {A : Type} [CommRing A] {m R : ℕ} (f : A →+* E) {B : ι → MvPowerSeries S E}
    (C : ι → MvPowerSeries S A) (link : ∀ i, MvPowerSeries.map f (C i) = B i) (src : Fin R → ι)
    (res : Fin R → ZMod m) (row : Fin R → (S →₀ ℕ)) :
    f (minor (sections m res (C ∘ src)) row).det = (minor (sections m res (B ∘ src)) row).det := by
  rw [f.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext i j
  change f (if (index S (row i) : ZMod m) = res j then coeff (row i) (C (src j)) else 0) =
    if (index S (row i) : ZMod m) = res j then coeff (row i) (B (src j)) else 0
  rw [← link, coeff_map]
  split <;> simp

end Columns

/-! ### Contact for all columns at once -/

section Contact
variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] {B : ι → MvPowerSeries S E}

/-- The conclusion of Lemma 14.3 for one family of columns, on finite families of monomials. -/
def Columns.Holds {m b N : ℕ} (x : Columns B m b N) (H q : ℕ) (δ : ℝ) : Prop :=
  ∀ (τ : E →+* ℂ) {I : Type} [Fintype I] (t : I → ℕ) (e : I → Fin x.R →₀ ℕ),
    Function.Injective (fun j => (t j, e j)) → (∀ j, t j ≤ H ∧ (e j).degree ≤ q) →
    ∀ z : I → ℂ, z ≠ 0 → ∃ i ≤ ⌊exp (upperCut H m δ)⌋₊ / 2, PowerSeries.coeff i
      (auxiliary (genuine (sections m x.res (B ∘ x.src)) (lowerCut H m) τ) t e z) ≠ 0

theorem Columns.contact {p₀ m p H N : ℕ} {M ε δ : ℝ} (w : Model B) (g : Good S p₀ M ε m)
    (ct : ContactFor S H m (I4Dispersa.cost S m w.d) p δ)
    (x : Columns B m (I4Dispersa.cost S m w.d) N) (q : ℕ) (hp : p.Prime) (lt : q < p)
    (place : Residual E w.a p (minor (sections m x.res (w.C ∘ x.src)) x.row).det) :
    x.Holds H q δ := by
  intro τ I _ t e inj bounds z hz
  let _ : Field place.k := place.field
  let _ : CharP place.k p := place.char
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero (period m) := ⟨g.period_pos.ne'⟩
  have eq : genuine (sections m x.res (w.C ∘ x.src)) (lowerCut H m) (complex τ w.ha) =
      genuine (sections m x.res (B ∘ x.src)) (lowerCut H m) τ := by
    funext j
    apply PowerSeries.ext
    intro n
    simp only [genuine, PowerSeries.coeff_mk, cut]
    split
    · let y := Function.invFun (index S) n
      change complex τ w.ha (if (index S y : ZMod m) = x.res j then coeff y (w.C (x.src j)) else 0) =
        τ (if (index S y : ZMod m) = x.res j then coeff y (B (x.src j)) else 0)
      split
      · simpa only [coeff_map] using congrArg (coeff y) (w.mapComplex τ (x.src j))
      · simp
    · simp
  rw [← eq]
  obtain ⟨_, _, one, db, fixed, num⟩ := atScale g w.D w.hd w.dd w.C w.num
  exact ct q hp lt place.red place.onto (complex τ w.ha) (faithful τ w.ha) x.res (w.C ∘ x.src)
    (den (period m) w.D) one db fixed (fun j => num (x.src j)) x.row (fun j => (x.band j).1) place.nz
    t e inj bounds z hz

/-- For large `H` the estimate holds for every family of columns: the prime `ℓ` is chosen for a family that fails,
if there is one. -/
theorem contact_all {p₀ : ℕ} (s : Scheme S p₀) (hs : PrimeSet S) {C : ℕ} {Y δ : ℝ}
    (gaps : SmoothGaps S C Y) (hd : 0 < δ) (small : δ * ((C : ℝ) + 1) ≤ 1 / 5) (w : Model B)
    {q : ℕ → ℕ} (sq : Subpower s.m q) :
    ∀ᶠ H in atTop, ∀ x : Columns B (s.m H) (I4Dispersa.cost S (s.m H) w.d)
      (Fintype.card ι * period (s.m H) ^ S.card), x.Holds H (q H) δ := by
  have pickBad (H : ℕ) : ∃ x : Columns B (s.m H) (I4Dispersa.cost S (s.m H) w.d)
      (Fintype.card ι * period (s.m H) ^ S.card), x.Holds H (q H) δ →
        ∀ y : Columns B (s.m H) (I4Dispersa.cost S (s.m H) w.d)
          (Fintype.card ι * period (s.m H) ^ S.card), y.Holds H (q H) δ := by
    by_cases h : ∀ y : Columns B (s.m H) (I4Dispersa.cost S (s.m H) w.d)
        (Fintype.card ι * period (s.m H) ^ S.card), y.Holds H (q H) δ
    · exact ⟨⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun j => j.elim0, Nat.zero_le _,
        by rw [Matrix.det_isEmpty]; exact one_ne_zero⟩, fun _ => h⟩
    · obtain ⟨y, hy⟩ := not_forall.1 h
      exact ⟨y, fun a => absurd a hy⟩
  choose x hx using pickBad
  have gr : Tendsto s.m atTop atTop := tendsto_natCast_atTop_iff.1 s.grow
  have rank : Subpower s.m fun H => Fintype.card (Fin (x H).R) := by
    intro ε he
    filter_upwards [s.costSmall (Fintype.card ι) ε he] with H l
    rw [Fintype.card_fin]
    have b : (x H).R ≤ I4Dispersa.cost S (s.m H) (Fintype.card ι) :=
      (x H).count.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
    exact (Nat.cast_le.mpr b).trans l
  obtain ⟨p, sp, r⟩ := minorPrime gr sq (s.costSmall w.d) rank w.ha w.D w.hd w.C
    (fun i => (w.num i).imp fun _ h => h.2) (fun H => (x H).src) (fun H => (x H).res)
    (fun H => (x H).row) (Eventually.of_forall fun H i => ((x H).band i).2)
    (Eventually.of_forall fun H e => (x H).det (by
      rw [← minor_map (into E w.ha) w.C w.link]
      exact (congrArg _ e).trans (map_zero _)))
  obtain ⟨M, hM⟩ := (Set.finite_range fun i : S => log (primes S i)).bddAbove
  filter_upwards [s.good 1 one_pos, ready_of_gap s (max 0 M) gaps hd (s.costSmall w.d) sp, r] with H g rd h
  refine hx H ?_
  obtain ⟨pr, lt, -, ⟨place⟩⟩ := h
  exact (x H).contact w g (rd.contact hs hd.le small (le_max_left 0 M)
    fun i => (hM ⟨i, rfl⟩).trans (le_max_right _ M)) (q H) pr lt place

end Contact

/-! ### From families of monomials to polynomials -/

theorem order_le_of_families {R H d N : ℕ} (g : Fin R → PowerSeries ℂ)
    (h : ∀ {I : Type} [Fintype I] (t : I → ℕ) (e : I → Fin R →₀ ℕ),
      Function.Injective (fun j => (t j, e j)) → (∀ j, t j ≤ H ∧ (e j).degree ≤ d) →
      ∀ z : I → ℂ, z ≠ 0 → ∃ i ≤ N / 2, PowerSeries.coeff i (auxiliary g t e z) ≠ 0)
    (P : MvPolynomial (Fin R) (Polynomial ℂ)) (ne : P ≠ 0) (dz : ∀ ν, (P.coeff ν).natDegree ≤ H)
    (dY : P.totalDegree ≤ d) :
    2 * (MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom g P).order ≤ N := by
  obtain ⟨i, hi, nz⟩ := h (I := ↥(range (H + 1) ×ˢ P.support)) (fun j => j.val.1) (fun j => j.val.2)
    (fun a b e => Subtype.ext e)
    (fun j => ⟨Nat.lt_succ_iff.1 (mem_range.1 (mem_product.1 j.property).1),
      (MvPolynomial.le_totalDegree (mem_product.1 j.property).2).trans dY⟩)
    (fun j => (P.coeff j.val.2).coeff j.val.1) (by
      intro z
      obtain ⟨ν, hν⟩ := MvPolynomial.ne_zero_iff.1 ne
      have t := congrFun z ⟨((P.coeff ν).natDegree, ν), mem_product.2
        ⟨mem_range.2 (Nat.lt_succ_of_le (dz ν)), MvPolynomial.mem_support_iff.2 hν⟩⟩
      exact hν (Polynomial.leadingCoeff_eq_zero.1 t))
  have e : auxiliary g (fun j : ↥(range (H + 1) ×ˢ P.support) => j.val.1) (fun j => j.val.2)
      (fun j => (P.coeff j.val.2).coeff j.val.1) =
      MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom g P := by
    rw [auxiliary, MvPolynomial.eval₂_eq,
      Finset.sum_coe_sort (range (H + 1) ×ˢ P.support) (fun x => (P.coeff x.2).coeff x.1 •
        ((∏ a ∈ x.2.support, g a ^ x.2 a) * PowerSeries.X ^ x.1)), Finset.sum_product_right]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have p : Polynomial.coeToPowerSeries.ringHom (P.coeff ν) =
        ∑ t ∈ range (H + 1), (P.coeff ν).coeff t • (PowerSeries.X ^ t : PowerSeries ℂ) := by
      refine PowerSeries.ext fun n => ?_
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, map_sum]
      simp only [map_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with hn
      · rfl
      · refine Polynomial.coeff_eq_zero_of_natDegree_lt ((dz ν).trans_lt ?_)
        simpa using hn
    rw [p, Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [smul_mul_assoc, mul_comm]
  rw [e] at nz
  calc 2 * (MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom g P).order ≤ 2 * (i : ℕ∞) := by
        gcongr
        exact PowerSeries.order_le i nz
    _ = ((2 * i : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ N := by exact_mod_cast (by omega : 2 * i ≤ N)

/-- The statement of **Lemma 14.3** (Contact for sections of a sparse series; label `sp:contact`) for the constant `C`
of (sp:gap).

The printed setting: `0 < δ < 1/(5(C+1))`; `m = m(H)` is a modulus as in Lemma 14.2 with `M = (log H)²`, so that
`(log H)² ≤ m < p₀ (log H)²`, `m` is coprime to `S` and the exponent of `(ℤ/m)ˣ` is `m^{o(1)}`; `U`, `L`, `N` are
(sp:parameters); the `B i` are rational over a number field `E`, with common denominator `D`, `D(0) = 1`; the columns
`C' j` are sections of the `B i` whose classes modulo polynomials are independent (the paper takes a basis among them),
and `g_j` is `C' j` restricted to `log s(a) ≥ U`.

If `d = m^{o(1)}` then for all large `H`, every nonzero `P ∈ ℂ[z, Y_1, …, Y_R]` with `deg_z P ≤ H` and total degree at
most `d` in `Y` has `ord_0 P(z, g(z)) ≤ N/2`. `P` is a polynomial in `Y` with coefficients in `ℂ[z]`. -/
def ContactStatement (hs : PrimeSet S) (C : ℕ) : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / (5 * ((C : ℝ) + 1)) → ∀ (p₀ : ℕ) (m : ℕ → ℕ),
    (∀ᶠ H : ℕ in atTop, (log H) ^ 2 ≤ m H ∧ (m H : ℝ) < p₀ * (log H) ^ 2 ∧
      ∀ q ∈ S, Nat.Coprime q (m H)) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, (Monoid.exponent (ZMod (m H))ˣ : ℝ) ≤ (m H : ℝ) ^ ε) →
    ∀ (E ι : Type) [Field E] [NumberField E] [Fintype ι] (B : ι → MvPowerSeries S E)
      (D : MvPolynomial S E), D.coeff 0 = 1 →
    (∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N) →
    ∀ d : ℕ → ℕ, (∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop, (d H : ℝ) ≤ (m H : ℝ) ^ ε) →
    ∀ᶠ H : ℕ in atTop,
      let U : ℝ := log H - (m H : ℝ) ^ (1 / 10 : ℝ)
      let L : ℝ := log H + (m H : ℝ) ^ (1 / 2 - δ / 2 : ℝ)
      let N : ℕ := ⌊exp L⌋₊
      ∀ (R : ℕ) (src : Fin R → ι) (res : Fin R → ZMod (m H)),
        let C' : Fin R → MvPowerSeries S E := fun j => sectionOf (m H) (B (src j)) (res j)
        IndependentClasses C' →
        ∀ (τ : E →+* ℂ) (P : MvPolynomial (Fin R) (Polynomial ℂ)), P ≠ 0 →
          (∀ ν, (P.coeff ν).natDegree ≤ H) → P.totalDegree ≤ d H →
          2 * (MvPolynomial.eval₂ Polynomial.coeToPowerSeries.ringHom
            (fun j => tailSeries hs U τ (C' j)) P).order ≤ N

/-- **Lemma 14.3** for every constant `C` that satisfies (sp:gap).
Uses: none; a constant `C` exists by input (b).
Difference: the lemma holds for every independent family of sections, not only for the chosen basis, and for every
embedding `τ` of `E`; the threshold for `H` does not depend on them. `p₀` is any natural number; `C` is an integer. -/
theorem lemma_14_3_of_gap (hs : PrimeSet S) {C : ℕ} {Y : ℝ} (gap : PowerGap S C Y) :
    ContactStatement hs C := by
  intro δ hδ small p₀ m hm hb E ι _ _ _ B D one rational d hd
  obtain ⟨s, rfl⟩ := scheme_of (S := S) hm hb
  obtain ⟨w⟩ := model D one B rational
  have sm : δ * ((C : ℝ) + 1) ≤ 1 / 5 := by
    have pos : (0 : ℝ) < 5 * ((C : ℝ) + 1) := by positivity
    have := (lt_div_iff₀ pos).1 small
    linarith
  filter_upwards [s.good 1 one_pos, contact_all s hs ((powerGap_iff hs).1 gap) hδ sm w hd] with H g all
  intro U L N R src res C' ind τ P ne dz dY
  obtain ⟨x, rfl, e1, e2⟩ := columns_of_independent g B w.E w.he w.de w.orig src res ind
  have e1 : src = x.src := e1
  have e2 : res = x.res := e2
  subst e1 e2
  have t : (fun j => tailSeries hs U τ (C' j)) =
      genuine (sections (s.m H) x.res (B ∘ x.src)) (lowerCut H (s.m H)) τ :=
    funext fun j => tailSeries_eq hs U τ C' j
  rw [t]
  exact order_le_of_families _ (all x τ) P ne dz dY

/-- **Lemma 14.3** with (sp:gap): there is an integer `C ≥ 1`, depending only on `S`, that satisfies (sp:gap) for all
large `T`, and the lemma holds for it. The lower bound for linear forms in the logarithms of the primes of `S` is the
hypothesis `logs`. Uses: none beyond `logs`. -/
theorem lemma_14_3_of_logs (hs : PrimeSet S) (logs : LogInput S) :
    ∃ C : ℕ, 1 ≤ C ∧ (∃ Y, PowerGap S C Y) ∧ ContactStatement hs C := by
  obtain ⟨A, X, ha, logs⟩ := logs
  have gap : PowerGap S (⌈2 * A⌉₊ + 1) (max X (exp 1)) :=
    (powerGap_iff hs).2 (gapsFromLogs hs logs ha (Nat.le_ceil _) le_rfl)
  exact ⟨_, Nat.le_add_left 1 _, ⟨_, gap⟩, lemma_14_3_of_gap hs gap⟩

end
end CandidateI.Sections
