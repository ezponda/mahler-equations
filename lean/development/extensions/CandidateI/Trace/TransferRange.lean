import CandidateI.ShiftsPrinted
import CandidateI.TransferPrinted
import CandidateI.CommonPrime
import CandidateI.Principal
import CandidateI.Trace.ScaleRange

/-!
# Lemma 6.2 (`transfer`) for every `J > 4 (C_d + 1)`

Printed statement (transfer.tex, Section 6.1 and Lemma `transfer`). For integers `M → ∞` put
`G = M²` and `s₀ = |S| + 2`; for a scale `H` and a number `J` let `𝒩` be the set of positive
integers up to `JH` divisible by a supported dilation `s ≥ H / M^{s₀}`, and `𝒯_d` the sums of at
most `d` members of `𝒩`. There is `C`, depending on the list, the field `E` and the point only,
such that for `d ≥ u ≥ 1`, `J > 4 (C_d + 1)` with `C_d` from Theorem 5.1, and `c₀ > 0`: if there
is `ℰ ⊂ [0, H] ∩ ℤ` with `|ℰ| ≥ c₀ H / G` and `|a - b| > G` for `a ≠ b` in `ℰ + 𝒯_d`, and if
`ρ c₀ - e (C + 2) δ > 0`, then there are `K₁, K₂ > 0` with `|R(ξ)|_v ≥ exp(-K₂ H)` at every
sufficiently large such scale and for every nonzero `R` over `𝓞_E` of degree at most `u` with
`H ≥ K₁ ℓ(R)`.

* `gapOrder_of_bound`: the order bound of Theorem 5.1 with constant `C` gives the location of the
  first coefficient of the auxiliary series (`GapOrder`) for every integer `J ≥ 3 C + 1`.
* `bound_of_order`: the transfer at integer scales for every such `J`.
* `transfer`: the printed statement, with `J` and `H` real.

`J` real reduces to the integer `⌈J⌉ - 1`, and `H` real to `⌈H⌉`: the set `𝒩` for the integer
data is contained in the printed one, and the density of `ℰ` changes by a factor tending to `1`,
absorbed by the strict inequality in the margin. The scales are those with `M² < H ≤ exp(A M)`, `A`
any real number; the estimates for them are in `CandidateI.Trace.ScaleRange`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto Finset Real NumberField MvPolynomial
open scoped Classical

namespace CandidateI.Trace.TransferRange

noncomputable section

/-! ### The order bound with an explicit constant -/

section Order
variable {I : Type} [Fintype I]

/-- The bound of Theorem 5.1 for the list `f` in joint degree at most `d`, with constant `C`. -/
def OrderBound (f : I → Series) (d C : ℕ) : Prop :=
  ∀ (H : ℕ) (P : MvPolynomial (Option I) K), P ≠ 0 →
    (∀ m ∈ P.support, m none ≤ H ∧ ∑ i, m (some i) ≤ d) →
    (aeval (fun o : Option I => o.elim PowerSeries.X f) P : Series).order ≤ (C * (H + 1) : ℕ)

/-- After clearing the rational prefix, the bound with constant `C` locates the first nonzero
coefficient below `J H - G` for every integer `J ≥ 3 C + 1`. -/
theorem gapOrder_of_bound {f : I → Series} {d C J : ℕ} (bound : OrderBound f d C)
    (hJ : 3 * C + 1 ≤ J) : GapOrder f d J := by
  intro H G gh τ r E ran L m P nz off U
  obtain ⟨Q, nq, deg, val⟩ := clearOffer f r.unit r.deg r.nums r.frac ran off nz
  have inputs : formalInputs f (fun _ => 0) =
      fun o : Option I => o.elim PowerSeries.X f := by
    funext o
    cases o <;> simp [formalInputs]
  have le := bound (H + r.m * d) Q nq fun m hm => ⟨(deg m hm).1, by
    have h := (deg m hm).2
    rw [Finsupp.degree_eq_sum, Fintype.sum_option] at h
    omega⟩
  rw [← inputs, val] at le
  obtain ⟨j, hj, h⟩ : ∃ j ≤ C * (H + r.m * d + 1),
      PowerSeries.coeff j ((r.D : Series) ^ d * aeval (formalInputs f τ) P) ≠ 0 := by
    by_contra! z
    have low := PowerSeries.nat_le_order
      ((r.D : Series) ^ d * aeval (formalInputs f τ) P) (C * (H + r.m * d + 1) + 1)
      fun i hi => z i (by omega)
    have h1 : C * (H + r.m * d + 1) + 1 ≤ C * (H + r.m * d + 1) := by
      exact_mod_cast low.trans le
    omega
  rw [PowerSeries.coeff_mul] at h
  obtain ⟨⟨b, w⟩, mem, t⟩ := exists_ne_zero_of_sum_ne_zero h
  have le' : b + w = j := mem_antidiagonal.mp mem
  obtain ⟨i, l, zero, ne, _⟩ :=
    earliest (le_refl w) (show PowerSeries.coeff w U ≠ 0 from right_ne_zero_of_mul t)
  refine ⟨i, ?_, zero, ne⟩
  have room := r.room
  have a := Nat.mul_le_mul_left C (show H + r.m * d + 1 ≤ 3 * H by omega)
  have e := Nat.mul_le_mul_right H hJ
  nlinarith

end Order

/-! ### The transfer at integer scales -/

section Integer
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} {y : I → F}

/-- The bound at integer scales for every integer `J ≥ 3 C_d + 1`, `C_d` any constant of
Theorem 5.1. The constant `C₀` of the margin is chosen before `ρ`, `d`, `J` and `c`; the constants
`k` and `C` of the bound do not depend on the factor `T` in `H ≤ 4 ^ (T M)`. -/
theorem bound_of_order (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (φ : K →+* F) {r : ℝ}
    (pos : 0 < r) (norm : ‖φ α‖ = exp (-r))
    (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i)) (a : ∀ i, Effective.Data S (f i)) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ρ : ℝ, 0 ≤ ρ → (Module.finrank ℚ L : ℝ) * ρ < r / 2 →
    ∀ d C_d : ℕ, OrderBound f d C_d → ∀ J : ℕ, 3 * C_d + 1 ≤ J → ∀ u ≤ d, ∀ c : ℝ,
      (Module.finrank ℚ L : ℝ) * (C₀ + 2) * (1 - (dimAt I (d - u) : ℝ) / dimAt I d) < ρ * c →
      ∃ k C : ℝ, 1 ≤ k ∧ 0 < C ∧ ∀ T : ℕ, 0 < T → ∃ M₁ : ℕ,
        Bound51 L φ y u k C (ScaleRange.Available hs a d J T M₁ c) := by
  have lt : ‖φ α‖ < 1 := by rw [norm, exp_lt_one_iff]; linarith
  obtain ⟨s, t⟩ := ScaleRange.pointTransfer hs sol φ lt vals a
  refine ⟨s, ?_⟩
  intro L inst sub η kind ext
  obtain ⟨ctl, Z, eq, pz, all⟩ := t L sub
  refine ⟨log Z + r / 2, add_nonneg (log_nonneg pz) (by linarith), ?_⟩
  intro ρ pr gap d C_d ob J hj u du c margin0
  have fr : (1 : ℝ) ≤ Module.finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hρ : ρ ≤ r / 2 := by nlinarith
  have margin : (Module.finrank ℚ L : ℝ) * (priceRate Z ρ + 2) *
      (1 - (dimAt I (d - u) : ℝ) / dimAt I d) < ρ * c := by
    refine lt_of_le_of_lt ?_ margin0
    apply mul_le_mul_of_nonneg_right _ (TransferPrinted.frac_nonneg du)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold priceRate
    linarith
  obtain ⟨k, C, pk, pc, all'⟩ :=
    ScaleRange.scaleBudgetOfMargin L ctl eq pz pr pos kind ext norm y gap du J margin
  refine ⟨k, C + 1, pk, by linarith, fun T pt => ?_⟩
  obtain ⟨M₀, j⟩ := all d T pt
  obtain ⟨m, budget⟩ := all' T pt
  refine ⟨M₀ + m, ?_⟩
  rintro H ⟨M, hm, gh, hi, E, ran, nd, density, ⟨sh⟩⟩ R nz deg h ph big house
  obtain ⟨b, rate⟩ := budget M (by omega) H gh hi E ran nd density sh R deg h ph big house
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (rate.trans (show C ≤ C + 1 by linarith)) (Nat.cast_nonneg H))))
    (j J (gapOrder_of_bound ob hj) M (by omega) H hi R b nz)

end Integer

/-! ### The printed objects -/

/-- The printed `𝒩`: positive integers up to `JH` divisible by a supported dilation
`s ≥ H / M^{|S|+2}`. -/
def multiples (S : Alphabet) (supported : ℕ → Prop) (M : ℕ) (J H : ℝ) : Set ℕ :=
  {n | 0 < n ∧ (n : ℝ) ≤ J * H ∧
    ∃ s : ℕ, supported s ∧ H / (M : ℝ) ^ (Fintype.card S + 2) ≤ s ∧ s ∣ n}

/-- Condition (`shifts`) of Lemma 6.2 at the scale `H`, with `G = M²`. -/
def SeparatedShifts (S : Alphabet) (supported : ℕ → Prop) (d M : ℕ) (J c₀ H : ℝ) : Prop :=
  ∃ E : Finset ℤ, (∀ j ∈ E, 0 ≤ j ∧ (j : ℝ) ≤ H) ∧ c₀ * H / (M : ℝ) ^ 2 ≤ E.card ∧
    ∀ x y : ℤ, (∃ j ∈ E, ∃ t ∈ sumsAtMost (multiples S supported M J H) d, x = j + t) →
      (∃ j ∈ E, ∃ t ∈ sumsAtMost (multiples S supported M J H) d, y = j + t) →
      x ≠ y → (M : ℝ) ^ 2 < |(x : ℝ) - y|

/-- The set of the integer data at `⌈H⌉`, `J'` lies in the printed set at `H`, `J`. -/
theorem multipleSet_subset {S : Alphabet} {supported : ℕ → Prop} {M J' : ℕ} {J H : ℝ}
    (pm : 0 < M) (h0 : 0 ≤ H) (room : (J' : ℝ) * (H + 1) ≤ J * H) :
    multipleSet S ⌈H⌉₊ M J' supported ⊆ multiples S supported M J H := by
  rintro n ⟨pn, hn, t, _, ht, low, dv⟩
  refine ⟨pn, ?_, t, ht, ?_, dv⟩
  · have h1 : (n : ℝ) ≤ (J' : ℝ) * (⌈H⌉₊ : ℝ) := by exact_mod_cast hn
    have h2 : (⌈H⌉₊ : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one h0).le
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans room)
  · have hM : (0 : ℝ) < (M : ℝ) ^ (Fintype.card S + 2) := pow_pos (Nat.cast_pos.mpr pm) _
    rw [div_le_iff₀ hM]
    have h1 : (⌈H⌉₊ : ℝ) ≤ (t : ℝ) * (M : ℝ) ^ (Fintype.card S + 2) := by exact_mod_cast low
    exact (Nat.le_ceil H).trans h1

/-- A real exponent `A` is covered by the integer factor `⌈A⌉ + 1`. -/
theorem exp_le_four_pow (A : ℝ) (M : ℕ) : exp (A * M) ≤ 4 ^ ((⌈A⌉₊ + 1) * M) := by
  have h1 : A * M ≤ (((⌈A⌉₊ + 1) * M : ℕ) : ℝ) * 1 := by
    push_cast
    nlinarith [Nat.le_ceil A, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have h2 : exp 1 ≤ 4 := by linarith [exp_one_lt_d9]
  calc exp (A * M) ≤ exp ((((⌈A⌉₊ + 1) * M : ℕ) : ℝ) * 1) := exp_le_exp.mpr h1
    _ = exp 1 ^ ((⌈A⌉₊ + 1) * M) := exp_nat_mul 1 _
    _ ≤ 4 ^ ((⌈A⌉₊ + 1) * M) := pow_le_pow_left₀ (exp_pos _).le h2 _

/-- The data of the truncation for symbols `B i`: a common denominator and its numerators. -/
theorem data_of_symbols {S : Alphabet} (hS : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j)) :
    ∃ a : ∀ i, Effective.Data S (I4Base.Operators.action hS (B i)),
      ∀ t, Effective.support a t ↔ FacePrinted.PrintedSupport B t := by
  obtain ⟨D, N, one, h⟩ := I4Base.Operators.commonVector B reg
  refine ⟨fun i => ⟨L, D, by rw [one]; exact one_ne_zero, N i,
    I4Base.Operators.action_clear hS (B i) D (N i) (h i), B i, h i⟩, fun t => Iff.rfl⟩

/-! ### The printed statement -/

/-- **Lemma 6.2 (`transfer`), printed form.** `B` are the symbols of the list, with independent
classes (the class basis retained in Section 6.1); `E` is any number field containing a finite set
of algebraic numbers attached to the list, the point and the place; `Extension φ E η` says that
`‖φ ·‖` is the absolute value of `K` at an archimedean (`η = 1`) or finite (`η = 0`) place.
`C` is chosen before `ρ`, `d`, `u`, `J`, `c₀`. `C_d` is any constant of Theorem 5.1 for the list
in degree `d`, and `J` is any real number larger than `4 (C_d + 1)`. The scales are those with
`M² < H ≤ exp(A M)`, `M ≥ M₀`: `A` is any real number, `M₀` depends on it, and `K₁`, `K₂` do not.

Difference: the printed scales have `log H ≍ M`. Here only the upper bound `log H ≤ A M` is
assumed, with `H > M²` in place of the lower bound.
Uses: none. -/
theorem transfer {S : Alphabet} (hS : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) :
    ∃ s : Constants, ∀ (E : IntermediateField ℚ K) [NumberField E], (s : Set K) ⊆ E →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ E η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → (Module.finrank ℚ E : ℝ) * ρ < -log ‖φ α‖ / 2 →
    ∀ d u : ℕ, 1 ≤ u → u ≤ d →
    ∀ C_d : ℕ, OrderBound (fun i => I4Base.Operators.action hS (B i)) d C_d →
    ∀ J : ℝ, 4 * ((C_d : ℝ) + 1) < J → ∀ c₀ : ℝ, 0 < c₀ →
    0 < ρ * c₀ - (Module.finrank ℚ E : ℝ) * (C + 2) *
      (1 - (dimAt I (d - u) : ℝ) / dimAt I d) →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ A : ℝ, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ H : ℝ,
      (M : ℝ) ^ 2 < H → H ≤ exp (A * M) →
      SeparatedShifts S (FacePrinted.PrintedSupport B) d M J c₀ H →
      ∀ R : MvPolynomial I (𝓞 E), R ≠ 0 → R.totalDegree ≤ u → K₁ * Thin.Final.ell R ≤ H →
        exp (-(K₂ * H)) ≤
          ‖Thin.Final.evalInt φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) R‖ := by
  have npos : 0 < ‖φ α‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr nz)
  have pos : 0 < -log ‖φ α‖ := neg_pos.mpr (log_neg npos lt)
  have sol := I4Base.Operators.solutions hS B reg
  obtain ⟨a, sup⟩ := data_of_symbols hS B reg
  obtain ⟨s, h⟩ := bound_of_order hS sol φ pos (by rw [neg_neg, exp_log npos])
    (hasValues51 hS sol φ lt) a
  refine ⟨s, fun E _ sub η kind ext => ?_⟩
  obtain ⟨C, pC, hC⟩ := h E sub η kind ext
  refine ⟨C, pC, ?_⟩
  intro ρ pρ gap d u _ du C_d ob J hJ c₀ pc₀ margin
  set e : ℝ := (Module.finrank ℚ E : ℝ) * (C + 2) *
    (1 - (dimAt I (d - u) : ℝ) / dimAt I d) with he
  have e0 : 0 ≤ e := by
    apply mul_nonneg (by positivity) (TransferPrinted.frac_nonneg du)
  -- the integer below `J`
  obtain ⟨J', hJ1, hJ2⟩ : ∃ J' : ℕ, (J' : ℝ) < J ∧ J ≤ J' + 1 := by
    have pJ : 0 < J := lt_trans (by positivity) hJ
    have h1 : 0 < ⌈J⌉₊ := Nat.ceil_pos.mpr pJ
    refine ⟨⌈J⌉₊ - 1, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one pJ.le]
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.le_ceil J]
  have hJ3 : 3 * C_d + 1 ≤ J' := by
    have h1 : (4 * (C_d + 1) : ℕ) < J' + 1 := by
      have : (4 : ℝ) * ((C_d : ℝ) + 1) < J' + 1 := hJ.trans_le hJ2
      exact_mod_cast this
    omega
  -- the smaller density
  set c : ℝ := (c₀ + e / ρ) / 2 with hc
  have ec : e / ρ < c₀ := by
    rw [div_lt_iff₀ pρ]
    linarith
  have cc : c < c₀ := by rw [hc]; linarith
  have c0 : 0 ≤ c := by
    have : 0 ≤ e / ρ := div_nonneg e0 pρ.le
    rw [hc]
    linarith
  have margin' : e < ρ * c := by
    have h1 : e / ρ < c := by rw [hc]; linarith
    rw [div_lt_iff₀ pρ] at h1
    linarith
  obtain ⟨k, C₂, pk, pC₂, all⟩ := hC ρ pρ.le gap d C_d ob J' hJ3 u du c margin'
  refine ⟨k, 2 * C₂, by linarith, by linarith, fun A => ?_⟩
  obtain ⟨M₁, bd⟩ := all (⌈A⌉₊ + 1) (Nat.succ_pos _)
  refine ⟨M₁ + 1 + ⌈(J' : ℝ) / (J - J')⌉₊ + ⌈c / (c₀ - c)⌉₊, ?_⟩
  intro M hM H low top' ⟨T, ran, dens, sep⟩ R Rne Rdeg big
  have top : H ≤ 4 ^ ((⌈A⌉₊ + 1) * M) := top'.trans (exp_le_four_pow A M)
  have pm : 0 < M := by omega
  have pm' : (1 : ℝ) ≤ M := by exact_mod_cast pm
  have MH : (M : ℝ) ≤ H := by nlinarith
  have pH : 0 < H := by linarith
  have room : (J' : ℝ) * (H + 1) ≤ J * H := by
    have h1 : (J' : ℝ) / (J - J') ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    have h2 := (div_le_iff₀ (sub_pos.mpr hJ1)).mp (h1.trans MH)
    nlinarith
  have thin : c * (H + 1) ≤ c₀ * H := by
    have h1 : c / (c₀ - c) ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    have h2 := (div_le_iff₀ (sub_pos.mpr cc)).mp (h1.trans MH)
    nlinarith
  have hH1 : (⌈H⌉₊ : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one pH.le).le
  have hH2 : H ≤ (⌈H⌉₊ : ℝ) := Nat.le_ceil H
  have incl := multipleSet_subset (S := S) (supported := Effective.support a) pm pH.le room
  have incl' : multiples S (Effective.support a) M J H ⊆
      multiples S (FacePrinted.PrintedSupport B) M J H := by
    rintro n ⟨pn, hn, t, ht, hl, dv⟩
    exact ⟨pn, hn, t, (sup t).mp ht, hl, dv⟩
  have sums := ShiftsPrinted.sumsAtMost_mono (incl.trans incl') d
  have av : ScaleRange.Available hS a d J' (⌈A⌉₊ + 1) M₁ c ⌈H⌉₊ := by
    refine ⟨M, by omega, ?_, Nat.ceil_le.mpr (by exact_mod_cast top), T.toList, ?_,
      T.nodup_toList, ?_, ⟨Effective.fromSeparation hS sol a pm ?_⟩⟩
    · have : ((M ^ 2 : ℕ) : ℝ) < (⌈H⌉₊ : ℝ) := by
        push_cast
        exact low.trans_le hH2
      exact_mod_cast this
    · intro j hj
      obtain ⟨h0, h1⟩ := ran j (mem_toList.mp hj)
      refine ⟨h0, ?_⟩
      have : (j : ℝ) ≤ ((⌈H⌉₊ : ℤ) : ℝ) := by
        push_cast
        exact h1.trans hH2
      exact_mod_cast this
    · rw [length_toList]
      have hG : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      have h1 := (div_le_iff₀ hG).mp dens
      push_cast
      calc c * (⌈H⌉₊ : ℝ) ≤ c * (H + 1) := mul_le_mul_of_nonneg_left hH1 c0
        _ ≤ c₀ * H := thin
        _ ≤ (M : ℝ) ^ 2 * T.card := by linarith
    · intro _
      rintro x ⟨j, hj, t, ht, rfl⟩ z ⟨j', hj', t', ht', rfl⟩ lt'
      have h1 := sep ((j + t : ℕ) : ℤ) ((j' + t' : ℕ) : ℤ)
        ⟨j, mem_toList.mp hj, t, sums ht, by push_cast; ring⟩
        ⟨j', mem_toList.mp hj', t', sums ht', by push_cast; ring⟩ (by exact_mod_cast lt'.ne)
      have h2 : ((j + t : ℕ) : ℝ) < ((j' + t' : ℕ) : ℝ) := by exact_mod_cast lt'
      rw [Int.cast_natCast, Int.cast_natCast, abs_sub_comm, abs_of_pos (sub_pos.mpr h2)] at h1
      have h3 : ((j + t + M ^ 2 : ℕ) : ℝ) < ((j' + t' : ℕ) : ℝ) := by
        push_cast at h1 ⊢
        linarith
      exact_mod_cast h3
  -- the polynomial over `K`
  let ι : 𝓞 E →+* K := (algebraMap E K).comp (algebraMap (𝓞 E) E)
  have inj : Function.Injective ι :=
    (algebraMap E K).injective.comp RingOfIntegers.coe_injective
  let P : MvPolynomial I K := MvPolynomial.map ι R
  have Pne : P ≠ 0 := fun z => Rne (MvPolynomial.map_injective _ inj (z.trans (map_zero _).symm))
  have Pdeg : P.totalDegree ≤ u := by
    have e1 : P.totalDegree = R.totalDegree := by
      unfold totalDegree
      rw [support_map_of_injective _ inj]
    rw [e1]
    exact Rdeg
  have house : IntegralHouse E P (exp (Thin.Final.ell R)) := by
    intro j
    refine ⟨(R.coeff j : E), ?_, RingOfIntegers.isIntegral_coe _, fun σ => ?_⟩
    · simp only [P, MvPolynomial.coeff_map]
      rfl
    · exact (norm_embedding_le_house _ σ.toRingHom).trans (Thin.Final.house_le_ell R j)
  have z := bd ⌈H⌉₊ av P Pne Pdeg _ (Thin.Final.ell_nonneg R) (big.trans hH2) house
  have ev : Thin.Final.evalInt φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) R =
      eval₂Hom φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) P := by
    simp only [P, Thin.Final.evalInt, eval₂Hom_map_hom]
    rfl
  rw [ev]
  refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) z
  calc C₂ * (⌈H⌉₊ : ℝ) ≤ C₂ * (2 * H) :=
        mul_le_mul_of_nonneg_left (by linarith) pC₂.le
    _ = 2 * C₂ * H := by ring

/-- The constants `C_d` of `transfer` exist when the classes of the symbols are independent
(Theorem 5.1). -/
theorem orderBound_exists {S : Alphabet} (hS : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (independent : LinearIndependent K fun i => I4Base.Operators.symbolClass (B i)) (d : ℕ) :
    ∃ C_d : ℕ, OrderBound (fun i => I4Base.Operators.action hS (B i)) d C_d :=
  Principal.theorem_5_1 hS B reg independent d

end

end CandidateI.Trace.TransferRange
