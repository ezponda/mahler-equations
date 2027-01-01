import CandidateI.Values.Density
import CandidateI.ShiftsPrinted
import CandidateI.Printed.Score

/-!
# Article I, Section 6, "How much density is sufficient": a density independent of `d, J`

Printed text (`transfer.tex`, end of the paragraph after Lemma 6.2): "In particular it suffices that `d c₀(d, J)` be
unbounded among pairs admitting arbitrarily large scales […]. Our two constructions give a positive constant independent
of `d, J`."

* `independent_of_constant`: if one `c₀ > 0` serves for all `d, J`, the values of a list with independent classes are
  algebraically independent over `K`. The degree restrictions are met with the constants `C_d` of Theorem 5.1.
* `largeScales_of_printed`: (shifts) at the scales `H = exp M` for every large integer `M`, in the form of
  `ShiftsPrinted.PrintedShifts`, gives the hypothesis on the scales. `ShiftsPrinted.shifts_printed` is this condition for the
  first construction, with `c₀ = (1 + 2·3^k)⁻¹` for all `d, J`.
* `score_separated`: the second construction, separation by phases (Lemma 7.1, `Printed.score`), gives (shifts) with
  `c₀ = 1/16` for all `d, J`.
* `independent_of_pack`: the first two combined, for the supply of moduli of the first construction. So the hypotheses of
  `independent_of_pairs` hold in the situation of Theorem 6.3.

The theorems of this module use no external input. The supply of moduli needs input (a); see `DensityInputs`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Effective Finset Real NumberField Filter
open CandidateI.Trace
open scoped Classical

namespace CandidateI.Values

noncomputable section

/-- The printed condition (shifts) at a real scale, as in `ShiftsPrinted`, is the one of Lemma 6.2. -/
theorem separated_of_printed {S : Alphabet} {supported : ℕ → Prop} {d J M : ℕ} {c₀ H : ℝ}
    (h : ShiftsPrinted.PrintedShifts S supported d J c₀ H M (M ^ 2)) :
    TransferRange.SeparatedShifts S supported d M J c₀ H := by
  obtain ⟨E, ran, dens, sep⟩ := h
  have gap {x y : ℤ} (h : x + ((M ^ 2 : ℕ) : ℤ) < y) : (M : ℝ) ^ 2 < (y : ℝ) - x := by
    have : ((x + ((M ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) < (y : ℝ) := Int.cast_lt.mpr h
    push_cast at this
    linarith
  refine ⟨E, ran, by push_cast at dens; exact dens, fun x y hx hy ne => ?_⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [abs_sub_comm]
    exact (gap (sep x y hx hy lt)).trans_le (le_abs_self _)
  · exact (gap (sep y x hy hx lt)).trans_le (le_abs_self _)

/-- **The second construction**: under the two tests of Lemma 7.1 on the phases, (shifts) holds with `c₀ = 1/16` at every
scale `H` for large `M`, whatever `d ≥ 1` and `J` are.
Uses: none. Difference: none; the existence of the phases is part of the proof of Theorem 2.8. -/
theorem score_separated {S : Alphabet} {L : Labels} {I : Type} (B : I → L → RowRing S) {d : ℕ} (pd : 1 ≤ d)
    (J : ℝ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ H : ℝ, 0 ≤ H →
    ∀ φ : Fin ⌈(10 ^ 10 : ℝ) * (d : ℝ) ^ 2 * Real.log ((M : ℝ) ^ 2)⌉₊ → ℝ,
      (∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ M ^ 3 → 1 / (M : ℝ) ^ 40 < |h * φ i - round (h * φ i)|) →
      (∀ n ∈ TransferRange.multiples S (FacePrinted.PrintedSupport B) M J H, ∃ i₀, ∀ i, i ≠ i₀ →
        |n * φ i - round (n * φ i)| ≤ J / (M : ℝ) ^ 52) →
      TransferRange.SeparatedShifts S (FacePrinted.PrintedSupport B) d M J (1 / 16) H := by
  obtain ⟨M₀, h⟩ := Printed.score B pd J
  refine ⟨M₀, fun M hM H hH φ adm test => ?_⟩
  have same : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ J * H ∧ ∃ s : ℕ, s ∈ Thin.Final.listSupport B ∧
      H / (M : ℝ) ^ (Fintype.card S + 2) ≤ s ∧ s ∣ n} =
      TransferRange.multiples S (FacePrinted.PrintedSupport B) M J H := by
    unfold TransferRange.multiples
    simp only [PrincipalNotation.support_mem]
  have g := h M hM H hH φ adm
  simp only [same] at g
  obtain ⟨E, ran, dens, sep⟩ := g test
  have gap {x y : ℤ} (h : x + ((M ^ 2 : ℕ) : ℤ) < y) : (M : ℝ) ^ 2 < (y : ℝ) - x := by
    have : ((x + ((M ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) < (y : ℝ) := Int.cast_lt.mpr h
    push_cast at this
    linarith
  refine ⟨E, ran, by push_cast at dens; exact dens, fun x y hx hy ne => ?_⟩
  rcases lt_or_gt_of_ne ne with lt | lt
  · rw [abs_sub_comm]
    exact (gap (sep x y hx hy lt)).trans_le (le_abs_self _)
  · exact (gap (sep y x hy hx lt)).trans_le (le_abs_self _)

/-- (shifts) with `H = exp M` for every sufficiently large integer `M` gives arbitrarily large scales. -/
theorem largeScales_of_printed {S : Alphabet} {supported : ℕ → Prop} {d J : ℕ} {c₀ : ℝ}
    (h : ∀ᶠ M : ℕ in atTop, ShiftsPrinted.PrintedShifts S supported d J c₀ (exp M) M (M ^ 2)) :
    LargeScales S supported d J c₀ := by
  have big : ∀ᶠ M : ℕ in atTop, (M : ℝ) ^ 2 < exp M := by
    have t := (tendsto_exp_div_pow_atTop 2).comp tendsto_natCast_atTop_atTop
    filter_upwards [t.eventually_gt_atTop 1, eventually_gt_atTop 0] with M hM pos
    have p : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    exact (one_lt_div p).mp hM
  refine ⟨1, fun M₀ => ?_⟩
  obtain ⟨M, hM, low, le⟩ := (h.and (big.and (eventually_ge_atTop M₀))).exists
  exact ⟨M, le, exp M, low, by rw [one_mul], separated_of_printed hM⟩

variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Section 6**: if (shifts) holds at arbitrarily large scales for all `d, J` with one density `c₀ > 0`, the values of a
list with independent classes are algebraically independent over `K`.
Uses: none. Difference: none beyond those of Lemma 6.2. -/
theorem independent_of_constant (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (independent : LinearIndependent K fun i => I4Base.Operators.symbolClass (B i))
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (hB : ∀ i j b, MvPowerSeries.coeff b (B i j) ∈ E)
    (hχ : ∀ (j : L) (a : ArticleI.Label), j.val = some a → (∃ i, B i j ≠ 0) →
      ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E) (η : ℝ) (kind : η = 0 ∨ η = 1) (ext : Extension φ E η)
    {c₀ : ℝ} (pc : 0 < c₀)
    (scales : ∀ d J : ℕ, LargeScales S (FacePrinted.PrintedSupport B) d J c₀) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K (values51 φ α fun i => I4Base.Operators.action hS (B i)) := by
  refine independent_of_unbounded hS B reg φ nz lt E hα hB hχ η kind ext fun X => ?_
  obtain ⟨C_d, ob⟩ := TransferRange.orderBound_exists hS B reg independent ⌈X / c₀⌉₊
  refine ⟨⌈X / c₀⌉₊, (4 * (C_d + 1) + 1 : ℕ), c₀, ?_, pc, ⟨C_d, ob, ?_⟩, scales _ _⟩
  · rw [← div_le_iff₀ pc]
    exact Nat.le_ceil _
  · push_cast
    linarith

/-- **The first construction through the paragraph.** For a supply of moduli with `k` regions for all `d, J`, as in the
proof of Theorem 6.3, the density is `(1 + 2·3^k)⁻¹` for all `d, J` and the values are algebraically independent.
Uses: none (the supply of moduli is a hypothesis). -/
theorem independent_of_pack (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (cnd : ∀ l : L, ∀ h : ArticleI.Label, l.val = some h → h.level.primeFactors ⊆ S)
    (independent : LinearIndependent K fun i => I4Base.Operators.symbolClass (B i))
    {D : MvPolynomial S K} {N : I → L → MvPolynomial S K} (one : MvPolynomial.constantCoeff D = 1)
    (hDN : ∀ i j, (D : RowRing S) * B i j = N i j) {ι : Type} [Fintype ι]
    (pack : ∀ d J : ℕ, PackingSupply (rows (PairconesPrinted.family
      (f := fun i => I4Base.Operators.action hS (B i)) hS B D N one hDN (fun _ => rfl) cnd)) ι d J)
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (hB : ∀ i j b, MvPowerSeries.coeff b (B i j) ∈ E)
    (hχ : ∀ (j : L) (a : ArticleI.Label), j.val = some a → (∃ i, B i j ≠ 0) →
      ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E) (η : ℝ) (kind : η = 0 ∨ η = 1) (ext : Extension φ E η) :
    (∀ d J : ℕ, LargeScales S (FacePrinted.PrintedSupport B) d J (density (3 ^ Fintype.card ι))) ∧
    (let _ := φ.toAlgebra
     AlgebraicIndependent K (values51 φ α fun i => I4Base.Operators.action hS (B i))) := by
  have scales : ∀ d J : ℕ,
      LargeScales S (FacePrinted.PrintedSupport B) d J (density (3 ^ Fintype.card ι)) :=
    fun d J => largeScales_of_printed (ShiftsPrinted.shifts_of_pack hS B (fun _ => rfl) cnd one hDN d J (pack d J))
  exact ⟨scales, independent_of_constant hS B reg independent φ nz lt E hα hB hχ η kind ext
    (by unfold density; positivity) scales⟩

end

end CandidateI.Values
