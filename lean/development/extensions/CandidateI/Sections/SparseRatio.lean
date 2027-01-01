import CandidateI.Sections.ContactPrinted
import ArticleOne.I4DispersaPrintedRatioBasis

/-!
# Article I, Section 14: the concentration bound (sp:ratio) for every `0 < δ < 1/(5(C+1))`

* `RatioStatement hs C`: the bound `#{n ∈ Ω_λ : log n ∈ I}/#Ω_λ ≤ m^{-δ/2 + o(1)}`, together with contact for the same prime
  and residue field; `C` is the constant of (sp:gap), fixed before `δ`, the list and the field.
* `ratio_of_gap`: the statement for every constant `C` that satisfies (sp:gap). No external input.
* `ratio_of_logs`: with the constant obtained from a lower bound for linear forms in logarithms.
The statements with input (b) are in `CandidateI.Sections.SparseRatioInputs`.
-/

set_option autoImplicit false

namespace CandidateI.Sections
noncomputable section
open ArticleI ArticleI.Manuscript I4Dispersa Finset Real Filter MvPowerSeries NumberField
open I4Base.Moduli hiding cost costPos size
open I4Base.Norm I4Base.Reduction
open scoped Classical

variable {S : Alphabet}

theorem ratio_count {p₀ : ℕ} (s : Scheme S p₀) {δ η M : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hM : 0 ≤ M)
    (b : ℕ → ℕ) (db : Subpower s.m b) :
    ∀ᶠ H in atTop, ∃ J : ℕ, 0 < J ∧ ((s.m H : ℝ) ^ (δ / 2 - η) ≤ J) ∧
      2 * (J * ((S.card : ℝ) * (b H) * M)) ≤ (s.m H : ℝ) ^ (δ / 2) := by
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

/-- **Proof of Lemma 14.3, the concentration bound (sp:ratio)**, for the constant `C` of (sp:gap).
For every `δ` with `0 < δ < 1/(5(C+1))` and every scheme `m = m(H)` of moduli of Lemma 14.2 (`Scheme`), for the prime
`ℓ = ℓ(H)`, the residue field and the section basis of the printed proof: the set `Ω_λ` is not empty and
`#{n ∈ Ω_λ : log n ∈ I}/#Ω_λ ≤ m^{-δ/2 + o(1)}` for every nonzero `λ` and every interval `I` of length at most `m^{1/5}`
(`PrintedRatio`), and contact holds for the same data (`I4Base.Reduction.Model.ContactAndPrintedRatio`). -/
def RatioStatement (S : Alphabet) (C : ℕ) : Prop :=
  ∀ (E ι : Type) [Field E] [NumberField E] [Fintype ι] (B : ι → MvPowerSeries S E) (D : MvPolynomial S E),
    D.coeff 0 = 1 → (∀ i, ∃ N : MvPolynomial S E, (D : MvPowerSeries S E) * B i = N) → IndependentClasses B →
    ∃ w : Model B, ∀ δ : ℝ, 0 < δ → δ < 1 / (5 * ((C : ℝ) + 1)) → ∀ (p₀ : ℕ) (s : Scheme S p₀),
      w.ContactAndPrintedRatio s δ

/-- The concentration bound for every constant `C` that satisfies (sp:gap). Uses: none.
Difference: `o(1)` is an arbitrary `η > 0` for all `m` large in terms of `η`; the bound is uniform over all section bases
and residue fields at the chosen prime. -/
theorem ratio_of_gap (hs : PrimeSet S) {C : ℕ} {Y : ℝ} (gap : PowerGap S C Y) : RatioStatement S C := by
  intro E ι _ _ _ B D hD clear ind
  obtain ⟨w⟩ := model D hD B clear
  refine ⟨w, fun δ hd lt p₀ s => ?_⟩
  have small : δ * ((C : ℝ) + 1) ≤ 1 / 5 := by
    have pos : (0 : ℝ) < 5 * ((C : ℝ) + 1) := by positivity
    have := (lt_div_iff₀ pos).1 lt
    linarith
  have gaps := (powerGap_iff hs).1 gap
  obtain ⟨M, hM⟩ := (Set.finite_range fun i : S => log (primes S i)).bddAbove
  have m0 : (0 : ℝ) ≤ max 0 M := le_max_left 0 M
  have mp (i : S) : log (primes S i) ≤ max 0 M := (hM ⟨i, rfl⟩).trans (le_max_right _ M)
  have db : Subpower s.m fun H => I4Dispersa.cost S (s.m H) w.d := s.costSmall w.d
  have bas : ∀ᶠ H in atTop, Nonempty (SectionBasis B (s.m H) w.d) := by
    filter_upwards [s.good 1 one_pos] with H g
    exact basisAt g w.E w.he w.de B ind w.orig
  intro q dq
  obtain ⟨p, sp, r⟩ := onBasis s dq w.ha w.D w.hd w.C (fun i => (w.num i).imp fun _ h => h.2) (into E w.ha) w.link bas
  refine ⟨p, sp, ?_, ?_⟩
  · filter_upwards [s.good 1 one_pos, ready_of_gap s (max 0 M) gaps hd db sp, r] with H g ready h
    obtain ⟨pr, lt, avoid, P, ⟨place⟩⟩ := h
    have ct : ContactFor S H (s.m H) (I4Dispersa.cost S (s.m H) w.d) (p H) δ := ready.contact hs hd.le small m0 mp
    refine ⟨pr, lt, avoid, P, ?_, ⟨place⟩⟩
    intro τ I inst
    exact P.fromResidual g ct w.C w.D w.hd w.dd w.num (q H) pr lt τ w.ha (w.mapComplex τ) place
  · intro η hη
    have eventual : ∀ᶠ H in atTop, (p H).Prime → ∀ (P : SectionBasis B (s.m H) w.d)
        (place : Residual E w.a (p H) (minor (sections (s.m H) P.res (w.C ∘ P.src)) P.row).det),
        P.PrintedRatioAt w.C place H δ η := by
      filter_upwards [s.good 1 one_pos, ready_of_gap s (max 0 M) gaps hd db sp,
        ratio_count s hd hη m0 _ db] with H g ready cost
      intro hp P place
      obtain ⟨J, jp, big, c⟩ := cost
      exact P.printedRatioAtResidual g hp w.C w.D w.hd w.dd w.num place
        fun r => ready.printedRatio hs hp hd.le small m0 mp J jp c big r
    obtain ⟨H₀, he⟩ := eventually_atTop.mp eventual
    refine ⟨(Finset.range H₀).sup s.m + 1, fun H large => he H ?_⟩
    by_contra! h
    have le : s.m H ≤ (Finset.range H₀).sup s.m := le_sup (mem_range.mpr h)
    omega

/-- The concentration bound with a constant `C ≥ 1` that depends only on `S` and satisfies (sp:gap) for all large `T`. The
lower bound for linear forms in the logarithms of the primes of `S` is the hypothesis `logs`. Uses: none beyond `logs`. -/
theorem ratio_of_logs (hs : PrimeSet S) (logs : LogInput S) :
    ∃ C : ℕ, 1 ≤ C ∧ (∃ Y, PowerGap S C Y) ∧ RatioStatement S C := by
  obtain ⟨A, X, ha, logs⟩ := logs
  have gap : PowerGap S (⌈2 * A⌉₊ + 1) (max X (exp 1)) :=
    (powerGap_iff hs).2 (gapsFromLogs hs logs ha (Nat.le_ceil _) le_rfl)
  exact ⟨_, Nat.le_add_left 1 _, ⟨_, gap⟩, ratio_of_gap hs gap⟩

end
end CandidateI.Sections
