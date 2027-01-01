import CandidateI.PairconesPrinted
import ArticleOne.I4ContactoStrict
import ArticleOne.I4ContactoWindows

/-!
# Theorem 6.3 (`paircones`): the sentence "(shifts) holds with `H = exp M`"

Printed (transfer.tex, Section 6.1 and Lemma 6.2): for integers `M → ∞`, `G = M²`,
`s₀ = |S| + 2`, a scale `H`, `B = H / M^{s₀}`; `𝒩` is the set of positive integers up to `JH`
divisible by a supported dilation `s ≥ B`, and `𝒯_d` the sums of at most `d` members of `𝒩`
(repetitions and the empty sum allowed). Condition (shifts): there is `ℰ ⊂ [0, H] ∩ ℤ` with
`|ℰ| ≥ c₀ H / G` and `|a − b| > G` for distinct `a, b ∈ ℰ + 𝒯_d`. Theorem 6.3 asserts it with
`H = exp M` for every sufficiently large integer `M` after `d, J` are fixed; its proof gives
`c₀ = (1 + 2·3^k)⁻¹`, `k` the number of regions.

* `printedN`, `PrintedShifts`: the printed objects, at a real scale `H`, for the printed support.
  The separation is stated as `x < y → x + G < y` on `ℰ + 𝒯_d` (equivalent to `|x − y| > G` for
  `x ≠ y`).
* `shifts_printed`: under the hypotheses of `CandidateI.PairconesPrinted.paircones_printed`, for
  all `d J`, eventually in `M`, `PrintedShifts` holds with `H = exp M` (the real number),
  `G = M²` and `c₀ = density (3^k) = (1 + 2·3^k)⁻¹`.

The stable layer works with the integer scale `level M = ⌈exp M⌉₊` (`Effective.windows`,
`boxScale`, `Available51`). The passage to the real scale `exp M`: a supported `s` satisfies
`s ≥ exp M / M^{s₀}` iff `s M^{s₀} ≥ ⌈exp M⌉₊` (integers), so the printed `𝒩` at `exp M` is
contained in the stable `multipleSet` at `level M` (`printedN_subset`); and the centres are taken
in `[0, ⌊exp M⌋₊]` (`Effective.centres` has its own range parameter), with
`⌊exp M⌋₊ + 1 > exp M` giving `|ℰ| ≥ c₀ exp M / G`.

Closure: through `Effective.strictSupply` with `I4Descenso.arithmetic` (subspace provider), as
the stable Theorem 6.3.
-/

noncomputable section

namespace CandidateI.ShiftsPrinted

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Effective Real Filter
open scoped Classical

/-- The printed `𝒩` at a real scale `H`: positive integers `n ≤ JH` divisible by a dilation `s`
allowed by `allow` with `s ≥ H / M^{|S|+2}`. -/
def printedN (S : Alphabet) (allow : ℕ → Prop) (H : ℝ) (M J : ℕ) : Set ℕ :=
  {n | 0 < n ∧ (n : ℝ) ≤ J * H ∧
    ∃ s : ℕ, allow s ∧ H / (M : ℝ) ^ (Fintype.card S + 2) ≤ s ∧ s ∣ n}

/-- The printed condition (shifts) at the real scale `H`, with `G` and `c₀`. -/
def PrintedShifts (S : Alphabet) (allow : ℕ → Prop) (d J : ℕ) (c₀ H : ℝ) (M G : ℕ) : Prop :=
  ∃ E : Finset ℤ, (∀ j ∈ E, 0 ≤ j ∧ (j : ℝ) ≤ H) ∧ c₀ * H / G ≤ E.card ∧
    ∀ x y : ℤ, (∃ j ∈ E, ∃ t ∈ sumsAtMost (printedN S allow H M J) d, x = j + t) →
      (∃ j ∈ E, ∃ t ∈ sumsAtMost (printedN S allow H M J) d, y = j + t) → x < y → x + G < y

theorem sumsAtMost_mono {A A' : Set ℕ} (h : A ⊆ A') : ∀ d, sumsAtMost A d ⊆ sumsAtMost A' d
  | 0 => le_rfl
  | d + 1 => by
    rintro n (hn | ⟨x, hx, y, hy, rfl⟩)
    · exact Or.inl (sumsAtMost_mono h d hn)
    · exact Or.inr ⟨x, sumsAtMost_mono h d hx, y, h hy, rfl⟩

/-- The centres of `boxScale`, with their range `[0, H₀]` chosen freely. -/
theorem separated {I ι : Type} [Fintype ι] {S : Alphabet} {f : I → Series}
    (a : ∀ i, Data S (f i)) {D : ι → ℕ} {d J M H₀ : ℕ} (p : ∀ i, 0 < D i)
    (div : ∀ t, support a t → Effective.level M ≤ t * M ^ (Fintype.card S + 2) →
      t ≤ J * Effective.level M → ∃ i, D i ∣ t)
    (gap : NoShort D (limits D d J (Effective.level M)) (M ^ 2)) :
    ∃ E : List ℤ, (∀ j ∈ E, 0 ≤ j ∧ j ≤ H₀) ∧ E.Nodup ∧
      H₀ + 1 ≤ (1 + 2 * M ^ 2 * 3 ^ Fintype.card ι) * E.length ∧
      ∀ j ∈ E, ∀ k ∈ E,
        ¬ clash (sumsAtMost (multipleSet S (Effective.level M) M J (support a)) d) (M ^ 2) j k := by
  let N := limits D d J (Effective.level M)
  have incl (n) (hn : n ∈ multipleSet S (Effective.level M) M J (support a)) :
      n ≤ J * Effective.level M ∧ ∃ i, D i ∣ n := by
    obtain ⟨pn, l, t, _, s, b, dv⟩ := hn
    obtain ⟨i, u⟩ := div t s b ((Nat.le_of_dvd pn dv).trans l)
    exact ⟨l, i, u.trans dv⟩
  apply centres (small D N) (wide D N)
    ⟨0, boxMem.mpr ⟨0, by simp, by simp [Effective.value]⟩⟩ (tripleCost D N)
  · exact fun _ hz _ ht _ hu => triple hz (inBox p incl ht) (inBox p incl hu)
  · intro z hz w hw l r
    obtain ⟨x, hx, rfl⟩ := boxMem.mp hz
    obtain ⟨y, hy, rfl⟩ := boxMem.mp hw
    have e : Effective.value D (fun i => x i - y i) = Effective.value D x - Effective.value D y := by
      simp only [Effective.value, sub_mul, Finset.sum_sub_distrib]
    apply sub_eq_zero.mp
    rw [← e]
    apply gap
    · intro i
      specialize hx i; specialize hy i
      simp only [Pi.zero_apply] at hx
      rw [abs_le]
      change _ ∧ _ ≤ 2 * (N i : ℤ)
      exact ⟨by change -(2 * (N i : ℤ)) ≤ _; omega, by omega⟩
    rw [e, abs_le]
    exact ⟨l, r⟩

variable {S : Alphabet} {I : Type} [Fintype I] {f : I → Series}

/-- The printed `𝒩` at `exp M` lies in the stable `multipleSet` at `level M = ⌈exp M⌉₊`. -/
theorem printedN_subset {allow allow' : ℕ → Prop} (h : ∀ s, allow s → allow' s)
    (smooth : ∀ s, allow s → Smooth S s) {M J : ℕ} (pm : 0 < M) :
    printedN S allow (exp M) M J ⊆ multipleSet S (Effective.level M) M J allow' := by
  rintro n ⟨pn, hn, s, hs, hsb, hsn⟩
  refine ⟨pn, ?_, s, smooth s hs, h s hs, ?_, hsn⟩
  · have e : (n : ℝ) ≤ J * (Effective.level M : ℝ) :=
      hn.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))
    exact_mod_cast e
  · have hM : (0 : ℝ) < (M : ℝ) ^ (Fintype.card S + 2) := pow_pos (Nat.cast_pos.mpr pm) _
    rw [div_le_iff₀ hM] at hsb
    show ⌈exp (M : ℝ)⌉₊ ≤ s * M ^ (Fintype.card S + 2)
    apply Nat.ceil_le.mpr
    exact_mod_cast hsb

omit [Fintype I] in
/-- The step from a packing supply to the printed (shifts): for a presentation of the symbols
(`D`, `N`) and any `PackingSupply` of its rows with `k` regions, (shifts) holds with `H = exp M`,
`G = M²`, `c₀ = (1 + 2·3^k)⁻¹` for every large `M`. No external input. -/
theorem shifts_of_pack (hs : PrimeSet S) {L : Labels} (B : I → L → RowRing S)
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {D : MvPolynomial S K} {N : I → L → MvPolynomial S K} (one : MvPolynomial.constantCoeff D = 1)
    (hDN : ∀ i j, (D : RowRing S) * B i j = N i j) {ι : Type} [Fintype ι] (d J : ℕ)
    (pack : PackingSupply (rows (PairconesPrinted.family hs B D N one hDN sym cnd)) ι d J) :
    ∀ᶠ M : ℕ in atTop, PrintedShifts S (FacePrinted.PrintedSupport B) d J
      (density (3 ^ Fintype.card ι)) (exp M) M (M ^ 2) := by
  have e : operatorSupport (PairconesPrinted.family hs B D N one hDN sym cnd) =
      FacePrinted.PrintedSupport B :=
    funext fun t => propext (PairconesPrinted.operatorSupport_iff hs B D N one hDN sym cnd t)
  have supp : ∀ t, FacePrinted.PrintedSupport B t →
      support (rows (PairconesPrinted.family hs B D N one hDN sym cnd)) t := by
    intro t ht
    rw [exactSupport, e]
    exact ht
  have smooth : ∀ t, FacePrinted.PrintedSupport B t → Smooth S t := by
    rintro t ⟨_, _, a', rfl, -⟩
    exact ⟨a', rfl⟩
  filter_upwards [pack, eventually_gt_atTop 0] with M hM pm
  obtain ⟨Dm, pd, div, gap⟩ := hM
  obtain ⟨E, ran, nd, count, ind⟩ := separated (H₀ := ⌊exp (M : ℝ)⌋₊) _ pd div gap
  have sub := printedN_subset (S := S) (J := J) supp smooth pm
  refine ⟨E.toFinset, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨h0, h1⟩ := ran j (List.mem_toFinset.mp hj)
    refine ⟨h0, ?_⟩
    have h2 : (j : ℝ) ≤ ((⌊exp (M : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (exp_pos _).le)
  · rw [List.toFinset_card_of_nodup nd]
    have hMr : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr pm) 2
    have hG : (1 : ℝ) ≤ (M : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr pm)
    have h1 : exp (M : ℝ) ≤ ((⌊exp (M : ℝ)⌋₊ : ℕ) : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have h2 : ((⌊exp (M : ℝ)⌋₊ : ℕ) : ℝ) + 1 ≤
        (1 + 2 * (M : ℝ) ^ 2 * (3 : ℝ) ^ Fintype.card ι) * (E.length : ℝ) := by
      exact_mod_cast count
    have h3 : (0 : ℝ) ≤ ((M : ℝ) ^ 2 - 1) * (E.length : ℝ) :=
      mul_nonneg (sub_nonneg.mpr hG) (Nat.cast_nonneg _)
    unfold density
    push_cast
    rw [div_le_iff₀ hMr, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  · rintro x y ⟨j, hj, t, ht, rfl⟩ ⟨k, hk, u, hu, rfl⟩ lt
    have ht' := sumsAtMost_mono sub d ht
    have hu' := sumsAtMost_mono sub d hu
    by_contra! h
    exact ind j (List.mem_toFinset.mp hj) k (List.mem_toFinset.mp hk)
      ⟨t, ht', u, hu', by omega, by omega, by omega⟩

/-- **Theorem 6.3, the sentence on (shifts), printed form.** Under the hypotheses of
`CandidateI.PairconesPrinted.paircones_printed`, for every `d, J`, for every sufficiently large
integer `M`, (shifts) holds at the scale `H = exp M` with `G = M²` and
`c₀ = (1 + 2·3^k)⁻¹` (`k` = number of regions), for the printed support of the symbols. The
supply is `Effective.strictSupply` with `I4Descenso.arithmetic` (subspace provider); the
version on Evertse's corollary is `CandidateTrust.PrintedInputs.shifts_of_evertse`. -/
theorem shifts_printed (hs : PrimeSet S) {L : Labels} (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, PairconesPrinted.PrintedLimit (FacePrinted.PrintedSupport B) x →
      ∃ i, ∀ p, b i p ≤ x p) (d J : ℕ) :
    ∀ᶠ M : ℕ in atTop, PrintedShifts S (FacePrinted.PrintedSupport B) d J
      (density (3 ^ Fintype.card ι)) (exp M) M (M ^ 2) := by
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  have e : operatorSupport (PairconesPrinted.family hs B D N one hDN sym cnd) =
      FacePrinted.PrintedSupport B :=
    funext fun t => propext (PairconesPrinted.operatorSupport_iff hs B D N one hDN sym cnd t)
  have cov' : LimitCover (operatorSupport (PairconesPrinted.family hs B D N one hDN sym cnd)) b := by
    rw [e]
    exact PairconesPrinted.limitCover_of_printed hs cov
  exact shifts_of_pack hs B sym cnd one hDN d J
    (strictSupply (PairconesPrinted.family hs B D N one hDN sym cnd) I4Descenso.arithmetic pb le
      strict cov' d J)

/-- **Theorem 6.3 (`paircones`) as printed**, both sentences in one statement: under the
printed strict cover of the limiting support of the symbols, (shifts) holds with `H = exp M`,
`G = M²`, `c₀ = (1 + 2·3^k)⁻¹` for every sufficiently large integer `M` after `d, J` are fixed
(`shifts_printed`), and the values at every `α` with `0 < |α| < 1` converge, with the value formula
and the affine ideal of Theorem 2.1(b) (`Specializes f α`, `paircones_printed`). -/
theorem paircones_full (hs : PrimeSet S) {L : Labels} (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (sym : ∀ i, f i = I4Base.Operators.action hs (B i))
    (cnd : ∀ l : L, ∀ h : Label, l.val = some h → h.level.primeFactors ⊆ S)
    {ι : Type} [Fintype ι] {b : ι → S → ℝ} (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (strict : ∑ i, (1 - ∑ p, b i p) < 1)
    (cov : ∀ x, PairconesPrinted.PrintedLimit (FacePrinted.PrintedSupport B) x →
      ∃ i, ∀ p, b i p ≤ x p) :
    (∀ d J : ℕ, ∀ᶠ M : ℕ in atTop, PrintedShifts S (FacePrinted.PrintedSupport B) d J
      (density (3 ^ Fintype.card ι)) (exp M) M (M ^ 2)) ∧
    ∀ α : K, InDisc α → Specializes f α :=
  ⟨fun d J => shifts_printed hs B reg sym cnd pb le strict cov d J,
    fun _ hx => PairconesPrinted.paircones_printed hs hx B reg sym cnd pb le strict cov⟩

end CandidateI.ShiftsPrinted
