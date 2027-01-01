import CandidateI.Trace.TransferField

/-!
# Article I, Section 6, "How much density is sufficient"

Printed text (`transfer.tex`, after Lemma 6.2): "For each fixed `u` it suffices to find one pair `d, J` satisfying the
stated degree restrictions for which (shifts) holds at arbitrarily large scales with the margin (margin). Indeed, we can
then exceed `K₁ ℓ(R)` for every fixed `R`. Any relation over `K` would give an integer relation by multiplying the
coefficient conjugates of its polynomial, keeping the variables fixed, and clearing denominators. Thus the values are
algebraically independent. In particular it suffices that `d c₀(d, J)` be unbounded among pairs admitting arbitrarily
large scales, since `δ_{t,d,u} ≤ t u / d`."

* `covered`: one pair for `u` bounds every nonzero `R` of degree at most `u` at all large admissible scales, so that
  `R(ξ) ≠ 0`.
* `independent_of_pairs`: one pair for each `u` gives the algebraic independence of the values over `K`.
* `fraction_le`: `δ_{t,d,u} ≤ t u / d`.
* `independent_of_unbounded`: it suffices that `d c₀` be unbounded.

The number field `E` is the one of Lemma 6.2. It need not be enlarged to contain the coefficients of a relation over `K`:
a relation over `K` gives one with integer coefficients, and integers lie in every `E`. Here this step is the invariance
of algebraic independence under the algebraic extension `K / ℤ` (in place of the product of the conjugates).

No external input is used in this module.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto Finset Real NumberField
open CandidateI.Trace
open scoped Classical

namespace CandidateI.Values

noncomputable section

/-! ### The scales -/

/-- A scale `H` of Section 6.1 with parameter `M`: `M² < H ≤ exp(A M)` and (shifts) holds with density `c₀`. -/
def GoodScale (S : Alphabet) (supported : ℕ → Prop) (d : ℕ) (J c₀ A : ℝ) (M : ℕ) (H : ℝ) : Prop :=
  (M : ℝ) ^ 2 < H ∧ H ≤ exp (A * M) ∧ TransferRange.SeparatedShifts S supported d M J c₀ H

/-- "(shifts) holds at arbitrarily large scales": `M → ∞`, with a fixed `A` in `log H ≤ A M`. -/
def LargeScales (S : Alphabet) (supported : ℕ → Prop) (d : ℕ) (J c₀ : ℝ) : Prop :=
  ∃ A : ℝ, ∀ M₀ : ℕ, ∃ M ≥ M₀, ∃ H : ℝ, GoodScale S supported d J c₀ A M H

/-- "The stated degree restrictions": `J > 4 (C_d + 1)` with a constant `C_d` of Theorem 5.1 for the list. -/
def DegreeRestriction {I : Type} [Fintype I] (f : I → Series) (d : ℕ) (J : ℝ) : Prop :=
  ∃ C_d : ℕ, TransferRange.OrderBound f d C_d ∧ 4 * ((C_d : ℝ) + 1) < J

/-- The density in (shifts) is at most `2`: the shifts themselves are separated. -/
theorem density_le {S : Alphabet} {supported : ℕ → Prop} {d M : ℕ} {J c₀ H : ℝ} (pm : 0 < M)
    (low : (M : ℝ) ^ 2 < H) (sh : TransferRange.SeparatedShifts S supported d M J c₀ H) : c₀ ≤ 2 := by
  obtain ⟨T, ran, dens, sep⟩ := sh
  have pG : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
  have pGz : (0 : ℤ) < (M : ℤ) ^ 2 := by positivity
  have zero := zeroSum (TransferRange.multiples S supported M J H) d
  have card : T.card ≤ (Finset.Icc (0 : ℤ) ⌊H / (M : ℝ) ^ 2⌋).card := by
    refine Finset.card_le_card_of_injOn (fun j => j / (M : ℤ) ^ 2) (fun j hj => ?_) ?_
    · obtain ⟨h0, h1⟩ := ran j hj
      refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.ediv_nonneg h0 pGz.le, Int.le_floor.mpr ?_⟩)
      rw [le_div_iff₀ pG]
      have h2 : ((j / (M : ℤ) ^ 2 * (M : ℤ) ^ 2 : ℤ) : ℝ) ≤ (j : ℝ) := by
        exact_mod_cast Int.ediv_mul_le j pGz.ne'
      push_cast at h2
      exact h2.trans h1
    · intro j hj j' hj' e
      by_contra ne
      have h := sep j j' ⟨j, hj, 0, zero, by simp⟩ ⟨j', hj', 0, zero, by simp⟩ ne
      have e' : j / (M : ℤ) ^ 2 = j' / (M : ℤ) ^ 2 := e
      have h1 := Int.emod_add_mul_ediv j ((M : ℤ) ^ 2)
      have h2 := Int.emod_add_mul_ediv j' ((M : ℤ) ^ 2)
      have b1 := Int.emod_nonneg j pGz.ne'
      have b2 := Int.emod_lt_of_pos j pGz
      have b3 := Int.emod_nonneg j' pGz.ne'
      have b4 := Int.emod_lt_of_pos j' pGz
      rw [e'] at h1
      have h3 : |j - j'| < (M : ℤ) ^ 2 := by
        rw [abs_lt]
        constructor <;> linarith
      have h4 : |(j : ℝ) - j'| < (M : ℝ) ^ 2 := by exact_mod_cast h3
      exact lt_asymm h h4
  have q0 : 0 ≤ H / (M : ℝ) ^ 2 := div_nonneg (pG.trans low).le pG.le
  have q1 : 1 < H / (M : ℝ) ^ 2 := (one_lt_div pG).mpr low
  have card' : (T.card : ℝ) ≤ H / (M : ℝ) ^ 2 + 1 := by
    rw [Int.card_Icc, sub_zero] at card
    have h5 : ((⌊H / (M : ℝ) ^ 2⌋ + 1).toNat : ℝ) = (⌊H / (M : ℝ) ^ 2⌋ : ℝ) + 1 := by
      have := Int.floor_nonneg.mpr q0
      have h6 : (((⌊H / (M : ℝ) ^ 2⌋ + 1).toNat : ℤ) : ℝ) = ((⌊H / (M : ℝ) ^ 2⌋ + 1 : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at h6
      exact h6
    calc (T.card : ℝ) ≤ ((⌊H / (M : ℝ) ^ 2⌋ + 1).toNat : ℝ) := by exact_mod_cast card
      _ = (⌊H / (M : ℝ) ^ 2⌋ : ℝ) + 1 := h5
      _ ≤ _ := by linarith [Int.floor_le (H / (M : ℝ) ^ 2)]
  have h7 : c₀ * (H / (M : ℝ) ^ 2) ≤ H / (M : ℝ) ^ 2 + 1 := by
    rw [← mul_div_assoc]
    exact dens.trans card'
  by_contra big
  nlinarith

/-! ### The fraction of conditions -/

theorem choose_ratio (m u : ℕ) (pos : 0 < m + u) (t : ℕ) :
    1 - (t : ℝ) * u / (m + u : ℕ) ≤ ((t + m).choose t : ℝ) / ((t + (m + u)).choose t : ℝ) ∧
      ((t + m).choose t : ℝ) / ((t + (m + u)).choose t : ℝ) ≤ 1 := by
  have pd : (0 : ℝ) < ((m + u : ℕ) : ℝ) := by exact_mod_cast pos
  have up (t : ℕ) : ((t + m).choose t : ℝ) / ((t + (m + u)).choose t : ℝ) ≤ 1 := by
    have h : (0 : ℝ) < ((t + (m + u)).choose t : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    rw [div_le_one h]
    exact_mod_cast Nat.choose_le_choose t (by omega)
  refine ⟨?_, up t⟩
  induction t with
  | zero => simp
  | succ t ih =>
    have pb : (0 : ℝ) < ((t + (m + u)).choose t : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have ea : ((t + 1 + m).choose (t + 1) : ℝ) * (t + 1) = (t + m + 1) * ((t + m).choose t : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (t + m) t
      rw [show t + 1 + m = t + m + 1 by omega]
      exact_mod_cast h.symm
    have eb : ((t + 1 + (m + u)).choose (t + 1) : ℝ) * (t + 1) =
        (t + (m + u : ℕ) + 1) * ((t + (m + u)).choose t : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (t + (m + u)) t
      rw [show t + 1 + (m + u) = t + (m + u) + 1 by omega]
      exact_mod_cast h.symm
    have pt : (0 : ℝ) < t + 1 := by positivity
    have pq : (0 : ℝ) < t + (m + u : ℕ) + 1 := by positivity
    have e : ((t + 1 + m).choose (t + 1) : ℝ) / ((t + 1 + (m + u)).choose (t + 1) : ℝ) =
        ((t + m).choose t : ℝ) / ((t + (m + u)).choose t : ℝ) * (1 - u / (t + (m + u : ℕ) + 1)) := by
      rw [← mul_div_mul_right _ _ pt.ne', ea, eb]
      field_simp
      push_cast
      ring
    rw [e]
    have b : (u : ℝ) / (t + (m + u : ℕ) + 1) ≤ u / (m + u : ℕ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg u) pd (by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)])
    have b0 : (0 : ℝ) ≤ u / (t + (m + u : ℕ) + 1) := by positivity
    have s : ((t + 1 : ℕ) : ℝ) * u / (m + u : ℕ) = (t : ℝ) * u / (m + u : ℕ) + u / (m + u : ℕ) := by
      push_cast
      ring
    rw [s]
    have := up t
    nlinarith

/-- **`δ_{t,d,u} ≤ t u / d`** for `d ≥ u`, `d ≥ 1`, with `t = #I` and `δ_{t,d,u} = 1 - D_{d-u} / D_d`,
`D_j = binom(t + j, t)`. -/
theorem fraction_le (I : Type) [Fintype I] {u d : ℕ} (pd : 0 < d) (du : u ≤ d) :
    1 - (dimAt I (d - u) : ℝ) / dimAt I d ≤ (Fintype.card I : ℝ) * u / d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' du
  have h := (choose_ratio m u pd (Fintype.card I)).1
  have e (n : ℕ) : dimAt I n = (Fintype.card I + n).choose (Fintype.card I) :=
    Nat.choose_symm_add.symm
  rw [Nat.add_sub_cancel, e, e]
  linarith

/-! ### The paragraph -/

section Transfer
open MvPolynomial
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **Section 6, "For each fixed `u` it suffices to find one pair `d, J`…"**, for the polynomials of degree at most `u`.
The setting and the constant `C` are those of Lemma 6.2 (`TransferField.transfer`). If for the given `u` one pair `d, J`
with `c₀` satisfies the degree restrictions and the margin, and (shifts) holds at arbitrarily large scales, then every
nonzero `R` over `𝓞 E` of degree at most `u` satisfies `|R(ξ)| ≥ exp(-K₂ H)` at every such scale with `M` large, where
`K₂` does not depend on `R`; there are such scales, so `R(ξ) ≠ 0`.
Uses: none. Difference: none beyond those of Lemma 6.2. -/
theorem covered (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (hB : ∀ i j b, MvPowerSeries.coeff b (B i j) ∈ E)
    (hχ : ∀ (j : L) (a : ArticleI.Label), j.val = some a → (∃ i, B i j ≠ 0) →
      ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E) (η : ℝ) (kind : η = 0 ∨ η = 1) (ext : Extension φ E η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → (Module.finrank ℚ E : ℝ) * ρ < -log ‖φ α‖ / 2 →
    ∀ u : ℕ, 1 ≤ u → ∀ (d : ℕ) (J c₀ A : ℝ), u ≤ d →
      DegreeRestriction (fun i => I4Base.Operators.action hS (B i)) d J → 0 < c₀ →
      0 < ρ * c₀ - (Module.finrank ℚ E : ℝ) * (C + 2) *
        (1 - (dimAt I (d - u) : ℝ) / dimAt I d) →
      (∀ M₀ : ℕ, ∃ M ≥ M₀, ∃ H : ℝ, GoodScale S (FacePrinted.PrintedSupport B) d J c₀ A M H) →
      ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ R : MvPolynomial I (𝓞 E), R ≠ 0 → R.totalDegree ≤ u →
        (∃ M₁ : ℕ, ∀ M ≥ M₁, ∀ H : ℝ, GoodScale S (FacePrinted.PrintedSupport B) d J c₀ A M H →
          exp (-(K₂ * H)) ≤
            ‖Thin.Final.evalInt φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) R‖) ∧
        Thin.Final.evalInt φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) R ≠ 0 := by
  obtain ⟨C, pC, main⟩ := TransferField.transfer hS B reg φ nz lt E hα hB hχ η kind ext
  refine ⟨C, pC, fun ρ pρ gap u hu d J c₀ A du ⟨C_d, ob, hJ⟩ pc margin scales => ?_⟩
  obtain ⟨K₁, K₂, p₁, p₂, all⟩ := main ρ pρ gap d u hu du C_d ob J hJ c₀ pc margin
  obtain ⟨M₀, bd⟩ := all A
  refine ⟨K₂, p₂, fun R Rne deg => ?_⟩
  have cov : ∀ M ≥ M₀ + 1 + ⌈K₁ * Thin.Final.ell R⌉₊, ∀ H : ℝ,
      GoodScale S (FacePrinted.PrintedSupport B) d J c₀ A M H → exp (-(K₂ * H)) ≤
        ‖Thin.Final.evalInt φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) R‖ := by
    rintro M hM H ⟨low, top, sh⟩
    refine bd M (by omega) H low top sh R Rne deg ?_
    have h1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
    have h2 : K₁ * Thin.Final.ell R ≤ M :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈K₁ * Thin.Final.ell R⌉₊ ≤ M))
    nlinarith
  refine ⟨⟨_, cov⟩, fun zero => ?_⟩
  obtain ⟨M, hM, H, good⟩ := scales (M₀ + 1 + ⌈K₁ * Thin.Final.ell R⌉₊)
  have h := cov M hM H good
  rw [zero, norm_zero] at h
  exact (exp_pos _).not_ge h

omit [Fintype I] in
/-- No relation with integer coefficients gives algebraic independence over `K`. -/
theorem independent_of_integers {F : Type} [NormedField F] (φ : K →+* F)
    (E : IntermediateField ℚ K) [NumberField E] (ξ : I → F)
    (h : ∀ R : MvPolynomial I (𝓞 E), R ≠ 0 → Thin.Final.evalInt φ ξ R ≠ 0) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K ξ := by
  let _ := φ.toAlgebra
  have int : AlgebraicIndependent ℤ ξ := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra ne
    have inj : Function.Injective (algebraMap ℤ (𝓞 E)) := (algebraMap ℤ (𝓞 E)).injective_int
    refine h (MvPolynomial.map (algebraMap ℤ (𝓞 E)) p)
      (fun z => ne (MvPolynomial.map_injective _ inj (z.trans (map_zero _).symm))) ?_
    rw [Thin.Final.evalInt, eval₂Hom_map_hom]
    rw [aeval_def] at hp
    rw [← hp, coe_eval₂Hom]
    congr 1
    exact RingHom.ext_int _ _
  have alg : Algebra.IsAlgebraic ℤ K :=
    (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ) (C := K)).mpr inferInstance
  exact int.extendScalars K

/-- **Section 6, "How much density is sufficient"**: if for each `u ≥ 1` there is one pair `d, J` satisfying the degree
restrictions, for which (shifts) holds at arbitrarily large scales with the margin (margin), the values of the list are
algebraically independent over `K`. The constant `C` of the margin is the one of Lemma 6.2: it depends on the list, the
field and the point, and it is chosen before `ρ` and the pairs.
Uses: none. Difference: none beyond those of Lemma 6.2. The coefficients of a relation need not lie in `E`. -/
theorem independent_of_pairs (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (hB : ∀ i j b, MvPowerSeries.coeff b (B i j) ∈ E)
    (hχ : ∀ (j : L) (a : ArticleI.Label), j.val = some a → (∃ i, B i j ≠ 0) →
      ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E) (η : ℝ) (kind : η = 0 ∨ η = 1) (ext : Extension φ E η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → (Module.finrank ℚ E : ℝ) * ρ < -log ‖φ α‖ / 2 →
      (∀ u : ℕ, 1 ≤ u → ∃ (d : ℕ) (J c₀ : ℝ), u ≤ d ∧
        DegreeRestriction (fun i => I4Base.Operators.action hS (B i)) d J ∧ 0 < c₀ ∧
        0 < ρ * c₀ - (Module.finrank ℚ E : ℝ) * (C + 2) *
          (1 - (dimAt I (d - u) : ℝ) / dimAt I d) ∧
        LargeScales S (FacePrinted.PrintedSupport B) d J c₀) →
      let _ := φ.toAlgebra
      AlgebraicIndependent K (values51 φ α fun i => I4Base.Operators.action hS (B i)) := by
  obtain ⟨C, pC, main⟩ := covered hS B reg φ nz lt E hα hB hχ η kind ext
  refine ⟨C, pC, fun ρ pρ gap pairs => independent_of_integers φ E _ fun R Rne => ?_⟩
  obtain ⟨d, J, c₀, du, res, pc, margin, A, scales⟩ :=
    pairs (max 1 R.totalDegree) (le_max_left _ _)
  obtain ⟨_, -, all⟩ := main ρ pρ gap _ (le_max_left _ _) d J c₀ A du res pc margin scales
  exact (all R Rne (le_max_right _ _)).2

/-- **Section 6**: "In particular it suffices that `d c₀(d, J)` be unbounded among pairs admitting arbitrarily large
scales, since `δ_{t,d,u} ≤ t u / d`." Neither `C` nor `ρ` occurs in the hypothesis.
Uses: none. Difference: none beyond those of Lemma 6.2. -/
theorem independent_of_unbounded (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (hB : ∀ i j b, MvPowerSeries.coeff b (B i j) ∈ E)
    (hχ : ∀ (j : L) (a : ArticleI.Label), j.val = some a → (∃ i, B i j ≠ 0) →
      ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E) (η : ℝ) (kind : η = 0 ∨ η = 1) (ext : Extension φ E η)
    (unbounded : ∀ X : ℝ, ∃ (d : ℕ) (J c₀ : ℝ), X ≤ d * c₀ ∧ 0 < c₀ ∧
      DegreeRestriction (fun i => I4Base.Operators.action hS (B i)) d J ∧
      LargeScales S (FacePrinted.PrintedSupport B) d J c₀) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K (values51 φ α fun i => I4Base.Operators.action hS (B i)) := by
  obtain ⟨C, pC, main⟩ := independent_of_pairs hS B reg φ nz lt E hα hB hχ η kind ext
  have pe : (0 : ℝ) < Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have pl : 0 < -log ‖φ α‖ :=
    neg_pos.mpr (log_neg (norm_pos_iff.mpr ((map_ne_zero φ).mpr nz)) lt)
  have pρ : 0 < -log ‖φ α‖ / (4 * Module.finrank ℚ E) := by positivity
  refine main (-log ‖φ α‖ / (4 * Module.finrank ℚ E)) pρ ?_ ?_
  · have : (Module.finrank ℚ E : ℝ) * (-log ‖φ α‖ / (4 * Module.finrank ℚ E)) = -log ‖φ α‖ / 4 := by
      field_simp
    rw [this]
    linarith
  intro u hu
  generalize -log ‖φ α‖ / (4 * Module.finrank ℚ E) = ρ at pρ
  set e : ℝ := (Module.finrank ℚ E : ℝ) * (C + 2) with he
  have e0 : 0 ≤ e := by positivity
  obtain ⟨d, J, c₀, big, pc, res, scales⟩ :=
    unbounded (2 * u + (e * (Fintype.card I * u) + 1) / ρ)
  have q0 : 0 ≤ (e * (Fintype.card I * u) + 1) / ρ := by positivity
  have c2 : c₀ ≤ 2 := by
    obtain ⟨A, all⟩ := scales
    obtain ⟨M, hM, H, low, -, sh⟩ := all 1
    exact density_le (by omega) low sh
  have du : u ≤ d := by
    have h : (2 * u : ℝ) ≤ 2 * d := by nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    exact_mod_cast (by linarith : (u : ℝ) ≤ d)
  have pd : 0 < d := by omega
  have pd' : (0 : ℝ) < d := by exact_mod_cast pd
  refine ⟨d, J, c₀, du, res, pc, ?_, scales⟩
  have fr := fraction_le I pd du
  have h1 : e * (1 - (dimAt I (d - u) : ℝ) / dimAt I d) ≤ e * (Fintype.card I * u / d) :=
    mul_le_mul_of_nonneg_left fr e0
  have h2 : e * (Fintype.card I * u) + 1 ≤ d * c₀ * ρ :=
    (div_le_iff₀ pρ).mp (by linarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)])
  have h3 : e * (Fintype.card I * u / d) < ρ * c₀ := by
    rw [← mul_div_assoc, div_lt_iff₀ pd']
    linarith
  linarith

end Transfer

end

end CandidateI.Values
