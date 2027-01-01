import CandidateI.PrincipalNotation
import CandidateI.ShiftsPrinted
import ArticleOne.I4ContactoAngleScoreComplete

/-!
# Lemma 7.1 (`score`): separation by phases

Article I, Section 7.1 (`phases.tex`, lines 30 to 39). `‖x‖` is the distance to the nearest integer,
written `|x - round x|`. The development proves the probabilistic part for sampled signs
(`I4Contacto.Angles.scoreSamplingPrinciple`) and passes to a list of functions; here the conclusion
is the printed condition (shifts) for the set `𝓝`, at any real scale.

* `centres_of_tails`: the choice of centres, for an arbitrary set of shifts.
* `score_any`: the lemma for an arbitrary set of shifts.
* `score`: Lemma 7.1 as printed.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles MeasureTheory Filter
open CandidateI.Thin.Final (listSupport)
open scoped ENNReal Classical

noncomputable section
namespace CandidateI.Printed

/-- The choice of centres from the two estimates on the sampled scores, for any set `A` of shifts
and any real scale `H ≥ 0`. -/
theorem centres_of_tails {ι : Type} [Fintype ι] {M d J : ℕ} (pm : 0 < M) (H : ℝ) (hH : 0 ≤ H)
    (A : Set ℕ) (θ : ι → ℝ) (tails : ScoreSamplingTails M d θ)
    (small : (d : ℝ) * (J / (M : ℝ) ^ 8) ≤ 1 / 4) {R : ℝ}
    (pR : 0 ≤ R) (cardinal : (Fintype.card ι : ℝ) ≤ R * M) (room : 2400 * R * d * J ≤ (M : ℝ) ^ 3)
    (test : ∀ a ∈ A, ∃ E : Finset ι, E.card ≤ 1 ∧ ∀ i ∉ E, near (θ i) a (J / (M : ℝ) ^ 52)) :
    ∃ 𝓔 : Finset ℤ, (∀ j ∈ 𝓔, 0 ≤ j ∧ (j : ℝ) ≤ H) ∧ 1 / 16 * H / (M ^ 2 : ℕ) ≤ 𝓔.card ∧
      ∀ x y : ℤ, (∃ j ∈ 𝓔, ∃ t ∈ sumsAtMost A d, x = j + t) →
        (∃ j ∈ 𝓔, ∃ t ∈ sumsAtMost A d, y = j + t) → x < y → x + (M ^ 2 : ℕ) < y := by
  let U := M ^ 44
  let ρ := (J : ℝ) / (M : ℝ) ^ 8
  let μ := phaseLaw ι U
  have pn : (M : ℝ) ≠ 0 := by exact_mod_cast pm.ne'
  have pU : 0 < U := Nat.pow_pos pm
  let : IsProbabilityMeasure μ := phaseLaw_probability pU
  obtain ⟨z, top, pair⟩ := tails
  have sampledTest (ω : ι → PhaseSample U) (n) (hn : n ∈ A) :
      ∃ E : Finset ι, E.card ≤ 1 ∧ ∀ i ∉ E, near (sampledAngle θ ω i) n ρ := by
    obtain ⟨E, cap, h⟩ := test n hn
    refine ⟨E, cap, fun i hi => ?_⟩
    let l := (ω i).1.val + 1
    have le : (l : ℝ) ≤ (M : ℝ) ^ 44 := by exact_mod_cast (Nat.succ_le_of_lt (ω i).1.isLt)
    obtain ⟨k, g⟩ := near_mul_angle (h i hi) l
    refine ⟨k, g.trans ((mul_le_mul_of_nonneg_right le (by positivity)).trans_eq ?_)⟩
    unfold ρ
    rw [show (52 : ℕ) = 44 + 8 by decide, pow_add]
    field_simp [pn]
  let bad : ℤ → Set (ι → PhaseSample U) := sampleMarginFail θ (M ^ 2) (d * ρ)
  have margin (j : ℤ) : μ (bad j) ≤ ENNReal.ofReal (1 / (100 * (M : ℝ) ^ 2)) := by
    refine (sampleMargin_bound pU θ (M ^ 2) (by positivity) small j).trans ?_
    have h := sampleMargin_numeric pm pR cardinal room
    have h₁ : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    have h₂ : 0 ≤ ((2 * M ^ 2 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [← ENNReal.ofReal_natCast (Fintype.card ι), ← ENNReal.ofReal_natCast (2 * M ^ 2 + 1),
      ← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul (mul_nonneg h₁ h₂)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat, ρ] using h
  have stable (j : ℤ) (ω : ι → PhaseSample U) (good : ω ∉ bad j) (h : ℤ) (hh : |h| ≤ (M ^ 2 : ℕ))
      (i : ι) (n : ℕ) (close : near (sampledAngle θ ω i) n (d * ρ)) :
      sampledSign θ ω i (j + h + n) = sampledSign θ ω i (j + h) := by
    have m : signMargin (sampledPhase θ ω i (j + h)) (d * ρ) := by
      by_contra fail
      exact good (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr
        ⟨h, Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh)), fail⟩⟩)
    have e := signNear m close
    unfold sampledSign sampledPhase at *
    push_cast
    rw [add_mul, ← add_assoc]
    simpa only [Int.cast_add] using e
  have meas₀ (j z₀ : ℤ) : MeasurableSet {ω : ι → PhaseSample U | z₀ ≤ ∑ i, sampledSign θ ω i j} :=
    measurableSet_le measurable_const (measurable_sampledScore θ j)
  -- the centres
  let G := M ^ 2
  let centres := Finset.Icc (0 : ℤ) ⌊H⌋₊
  let hit (j : ℤ) : Set (ι → PhaseSample U) := {ω | z + 2 * d ≤ ∑ i, sampledSign θ ω i j}
  let lose (j : ℤ) : Set (ι → PhaseSample U) := {ω | z - 2 * d ≤ ∑ i, sampledSign θ ω i j}
  let rejected (j : ℤ) := bad j ∪ ⋃ h ∈ neighbours G, lose (j + h)
  let good (j : ℤ) := hit j \ rejected j
  let p : ℝ := 1 / (16 * (M : ℝ) ^ 2)
  have ppos : 0 < p := by unfold p; positivity
  have mbad (j : ℤ) : MeasurableSet (bad j) := measurableSet_sampleMarginFail θ _ _ j
  have meas (j : ℤ) : MeasurableSet (good j) :=
    (meas₀ j _).diff ((mbad j).union (MeasurableSet.biUnion
      (neighbours G).countable_toSet (fun h _ => meas₀ (j + h) _)))
  have retained (j : ℤ) (_ : j ∈ centres) : ENNReal.ofReal p ≤ μ (good j) := by
    refine (pointwiseRetention μ (neighbours G) (hit j) (bad j) (fun h => lose (j + h))
      (meas₀ j _) (mbad j) (fun h _ => meas₀ (j + h) _) (top j) (margin j)
      (fun h hh => pair j h hh) ?_).le
    rw [card_neighbours]
    simpa only [Nat.cast_pow] using scoreBudget (G := M ^ 2) (Nat.pow_pos pm)
  have num : (H : ℝ) < centres.card := by
    have e : centres.card = ⌊H⌋₊ + 1 := by unfold centres; rw [Int.card_Icc]; omega
    rw [e]
    push_cast
    exact Nat.lt_floor_add_one H
  have bound : (⌊H * p⌋₊ : ENNReal) < (centres.card : ENNReal) * ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast centres.card,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have positive : 0 < (centres.card : ℝ) * p := mul_pos (hH.trans_lt num) ppos
    refine (ENNReal.ofReal_lt_ofReal_iff positive).mpr ?_
    exact (Nat.floor_le (mul_nonneg hH ppos.le)).trans_lt (mul_lt_mul_of_pos_right num ppos)
  obtain ⟨ω, hω⟩ := existsManyCentres μ centres good (fun j _ => meas j) retained bound
  let C : Finset ℤ := centres.filter fun j => ω ∈ good j
  have member (j : ℤ) (hj : j ∈ C) : j ∈ centres ∧ ω ∈ good j := Finset.mem_filter.mp hj
  have size : H * p ≤ C.card := by
    have h : ⌊H * p⌋₊ < C.card := by
      convert hω
    exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast Nat.succ_le_of_lt h)
  have range (j : ℤ) (hj : j ∈ C) : 0 ≤ j ∧ j ≤ ⌊H⌋₊ := Finset.mem_Icc.mp (member j hj).1
  refine ⟨C, fun j hj => ⟨(range j hj).1, ?_⟩, ?_, ?_⟩
  · have h : (j : ℝ) ≤ ((⌊H⌋₊ : ℤ) : ℝ) := by exact_mod_cast (range j hj).2
    refine h.trans ?_
    push_cast
    exact Nat.floor_le hH
  · refine le_trans (le_of_eq ?_) size
    unfold p
    push_cast
    field_simp
  · have sep := scoreSeparation (sampledAngle θ ω) (sampledSign θ ω) (fun i j => signUnit _)
      (A := A) (δ := ρ) (by positivity) (d := d) (G := M ^ 2) (sampledTest ω) C.toList z
      (fun j hj => stable j ω fun h => (member j (Finset.mem_toList.mp hj)).2.2 (Or.inl h))
      (fun j hj => (member j (Finset.mem_toList.mp hj)).2.1)
      (fun j hj h hn ha => lt_of_not_ge fun le => (member j (Finset.mem_toList.mp hj)).2.2
        (Or.inr (Set.mem_iUnion₂.mpr
          ⟨h, mem_neighbours.mpr ⟨hn, by exact_mod_cast ha⟩, le⟩)))
    rintro x y ⟨j, hj, t, ht, rfl⟩ ⟨k, hk, u, hu, rfl⟩ lt
    have mem (j : ℤ) (hj : j ∈ C) (t : ℕ) (ht : t ∈ sumsAtMost A d) :
        ∃ n : ℕ, (n : ℤ) = j + t ∧ n ∈ shifted C.toList A d := by
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (range j hj).1
      exact ⟨m + t, by push_cast; rfl, m, Finset.mem_toList.mpr hj, t, ht, rfl⟩
    obtain ⟨a, ea, ha⟩ := mem j hj t ht
    obtain ⟨b, eb, hb⟩ := mem k hk u hu
    rw [← ea, ← eb] at lt ⊢
    exact_mod_cast sep a ha b hb (by exact_mod_cast lt)

/-- Lemma 7.1 for an arbitrary set `A` of shifts in place of `𝓝`, and an integer `J`. The threshold
for `M` depends only on `d` and `J`. -/
theorem score_any {d : ℕ} (pd : 0 < d) (J : ℕ) : ∀ᶠ M : ℕ in atTop, ∀ (H : ℝ), 0 ≤ H →
    ∀ (A : Set ℕ) (φ : Fin (scoreCount M d) → ℝ),
    (∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ M ^ 3 → 1 / (M : ℝ) ^ 40 < |h * φ i - round (h * φ i)|) →
    (∀ n ∈ A, ∃ i₀, ∀ i, i ≠ i₀ → |n * φ i - round (n * φ i)| ≤ J / (M : ℝ) ^ 52) →
    ∃ 𝓔 : Finset ℤ, (∀ j ∈ 𝓔, 0 ≤ j ∧ (j : ℝ) ≤ H) ∧ 1 / 16 * H / (M ^ 2 : ℕ) ≤ 𝓔.card ∧
      ∀ x y : ℤ, (∃ j ∈ 𝓔, ∃ t ∈ sumsAtMost A d, x = j + t) →
        (∃ j ∈ 𝓔, ∃ t ∈ sumsAtMost A d, y = j + t) → x < y → x + (M ^ 2 : ℕ) < y := by
  let N := 2 * (10 ^ 10 : ℝ) * (d : ℝ) ^ 2
  let R := N + 1
  have pN : 0 ≤ N := by unfold N; positivity
  have pR : 0 ≤ R := by unfold R; positivity
  filter_upwards [scoreSamplingPrinciple pd, eventually_ge_atTop 1,
    eventually_ge_atTop ⌈2400 * R * d * J⌉₊, eventually_ge_atTop (4 * d * J)]
    with M tails m₀ big enough
  intro H hH A φ adm test
  have pm : 0 < M := m₀
  have o : 1 ≤ (M : ℝ) := by exact_mod_cast pm
  have p : 0 < (M : ℝ) := Nat.cast_pos.mpr pm
  have eq : scoreCount M d = ⌈N * Real.log M⌉₊ := by
    unfold scoreCount N
    rw [Real.log_pow]
    congr 1
    push_cast
    ring
  let T := Finset.range (scoreCount M d)
  let θ : ↥T → ℝ := fun i => φ ⟨i.val, Finset.mem_range.mp i.property⟩
  have law := tails T θ (Finset.card_range _) fun i h h1 h2 k =>
    (adm _ h h1 h2).trans_le (round_le _ k)
  have r := (Nat.le_ceil (2400 * R * d * J)).trans (Nat.cast_le.mpr big)
  have room := r.trans (show (M : ℝ) ≤ (M : ℝ) ^ 3 by
    have g := pow_le_pow_right₀ o (show 1 ≤ (3 : ℕ) by decide)
    simpa only [pow_one] using g)
  have range : (Fintype.card ↥T : ℝ) ≤ R * M := by
    rw [Fintype.card_coe, Finset.card_range, eq]
    have h := (Nat.ceil_lt_add_one (mul_nonneg pN (Real.log_nonneg o))).le
    have le := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos p) pN
    unfold R
    nlinarith only [h, le, pN, o]
  have small : (d : ℝ) * (J / (M : ℝ) ^ 8) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have g := pow_le_pow_right₀ o (show 1 ≤ (8 : ℕ) by decide)
    rw [pow_one] at g
    have g' : (4 : ℝ) * d * J ≤ M := by exact_mod_cast enough
    linarith only [g'.trans g]
  refine centres_of_tails pm H hH A θ law small pR range room fun n hn => ?_
  obtain ⟨i₀, h⟩ := test n hn
  refine ⟨{⟨i₀.val, Finset.mem_range.mpr i₀.isLt⟩}, (Finset.card_singleton _).le, fun i hi => ?_⟩
  refine ⟨round (n * θ i), h _ fun e => hi (Finset.mem_singleton.mpr (Subtype.ext ?_))⟩
  exact congrArg Fin.val e

/-- **Lemma 7.1 (`score`).** Let `G = M²` and `N = ⌈10¹⁰ d² log G⌉`. Suppose phases `φ_1, …, φ_N`
satisfy `‖h φ_i‖ > M⁻⁴⁰` for `1 ≤ h ≤ M³` and `‖n φ_i‖ ≤ J M⁻⁵²` for `n ∈ 𝓝`, where the second test
may fail at one index `i` for each `n`. Then (shifts) holds with `c₀ = 1/16` for large `M`. The set
`𝓝` consists of the positive integers up to `J H` divisible by a supported dilation
`s ≥ H / M^{|S|+2}`, and `sumsAtMost 𝓝 d` is `𝓣_d`.
Uses: none.
Difference: the scale `H ≥ 0` is arbitrary; the paper takes `log H ≍ M`. The threshold for `M`
depends only on `d` and `J`. -/
theorem score {S : Alphabet} {L : Labels} {I : Type} (B : I → L → RowRing S) {d : ℕ} (pd : 1 ≤ d)
    (J : ℝ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ H : ℝ, 0 ≤ H →
    let N : Set ℕ := {n | 0 < n ∧ (n : ℝ) ≤ J * H ∧
      ∃ s : ℕ, s ∈ listSupport B ∧ H / (M : ℝ) ^ (Fintype.card S + 2) ≤ s ∧ s ∣ n}
    ∀ φ : Fin ⌈(10 ^ 10 : ℝ) * (d : ℝ) ^ 2 * Real.log ((M : ℝ) ^ 2)⌉₊ → ℝ,
      (∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ M ^ 3 → 1 / (M : ℝ) ^ 40 < |h * φ i - round (h * φ i)|) →
      (∀ n ∈ N, ∃ i₀, ∀ i, i ≠ i₀ → |n * φ i - round (n * φ i)| ≤ J / (M : ℝ) ^ 52) →
      ∃ 𝓔 : Finset ℤ, (∀ j ∈ 𝓔, 0 ≤ j ∧ (j : ℝ) ≤ H) ∧ 1 / 16 * H / (M ^ 2 : ℕ) ≤ 𝓔.card ∧
        ∀ x y : ℤ, (∃ j ∈ 𝓔, ∃ t ∈ sumsAtMost N d, x = j + t) →
          (∃ j ∈ 𝓔, ∃ t ∈ sumsAtMost N d, y = j + t) → x < y → x + (M ^ 2 : ℕ) < y := by
  obtain ⟨M₀, h⟩ := eventually_atTop.mp (score_any pd ⌈J⌉₊)
  refine ⟨M₀, fun M hM H hH φ adm test => h M hM H hH _ φ adm fun n hn => ?_⟩
  obtain ⟨i₀, near⟩ := test n hn
  exact ⟨i₀, fun i hi => (near i hi).trans
    (div_le_div_of_nonneg_right (Nat.le_ceil J) (by positivity))⟩

end CandidateI.Printed
