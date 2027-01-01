import ArticleOne.I4ContactoSlope

/-!
# Lemma `incrementtests` (increments at positive slope) in the printed shape

The stable `I4Contacto.positiveIncrement` gives, in the setting of the fixed
space (`(1 - X_p U) fᵢ = expression`, slope `r > log p`, extreme exponent `u`
with `logWeight u = 0` and `u_p > 0`, cone and `FastList` conditions), integers
`B, M` and the row test `rowTestZ D` for the increments under every `ξ` of order
`p^(k u_p)`, `k ≥ B`, and every `D` with `2D < s(u)^(k-B)`, `D < s(u)^(k-M)`.

`incrementtests` below restates it with the quantifiers of the printed lemma:
there is `δ > 0` such that for all large `k` and every `ξ` of order `p^n`,
`n = k u_p`, an identity `∑ Aᵢ Δ_ξ fᵢ = A₀` with `deg Aᵢ < δ β^n` (`i ≥ 0`)
forces every `Aᵢ` to vanish. Here `β = exp r`; the printed `β = p exp σ` is
`exp r` when `r = log p + σ` is the weight of the extreme ray
(`index_eq_exp`: `s(u) = (exp r)^(u_p)`, so `β^n = s(u)^k`).

Restriction (why the coverage row stays partial): only the orders `p^n` with
`u_p ∣ n` are covered; the printed lemma claims every large `n` (the general
step is the detection argument of Lemma `edgedetection`), and the setting is
the stable one (`FastList`, one operator `1 - X_p U`), not the printed list
`f_*` of largest slope `σ`.
-/

set_option autoImplicit false
open ArticleI MvPolynomial Real I4Contacto
open scoped Classical

namespace CandidateI.Increments
noncomputable section

variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

/-- The dilation of the extreme exponent: `s(u) = (exp r)^(u_p)` when `u` has
weight zero for the slope `r`. -/
theorem index_eq_exp (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (wu : logWeight hs x r u = 0) : (index S u : ℝ) = Real.exp r ^ (u x) := by
  have h0 : Real.log (index S u : ℝ) - (u x : ℝ) * r = 0 := wu
  have hl : Real.log (index S u : ℝ) = (u x : ℝ) * r := sub_eq_zero.mp h0
  have spos : (0 : ℝ) < index S u := by exact_mod_cast indexPos hs u
  calc (index S u : ℝ) = Real.exp (Real.log (index S u : ℝ)) := (Real.exp_log spos).symm
    _ = Real.exp ((u x : ℝ) * r) := by rw [hl]
    _ = Real.exp r ^ (u x) := Real.exp_nat_mul r (u x)

/-- **Lemma `incrementtests`, printed quantifiers, orders `p^n` with `u_p ∣ n`.** -/
theorem incrementtests (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (slope : log x.val < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*U) (f i) = expression S L (N i))
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0)
    (fast : FastList x (logWeight hs x r) (1-X x*U) N) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ k ≥ n₀, ∀ g : Rot x.val,
      IsPrimitiveRoot (rootVal x.val g) (x.val ^ (k * u x)) →
      ∀ (A : ι → Polynomial K) (A₀ : Polynomial K),
        (∀ i, ((A i).natDegree : ℝ) < δ * Real.exp r ^ (k * u x)) →
        ((A₀.natDegree : ℝ) < δ * Real.exp r ^ (k * u x)) →
        ∑ i, (A i : Series) * increment (f i) g = (A₀ : Series) →
        (∀ i, A i = 0) ∧ A₀ = 0 := by
  obtain ⟨B, M, test⟩ := positiveIncrement hs x u r slope wu px U N f z eq cone fast
  have spos : 0 < index S u := indexPos hs u
  have s1 : 1 ≤ index S u := spos
  let m := max B M
  have sm : (0 : ℝ) < (index S u : ℝ) ^ m := by positivity
  refine ⟨1 / (4 * (index S u : ℝ) ^ m), by positivity, m, ?_⟩
  intro k hk g prim A A₀ hA hA₀ rel
  have hkB : B ≤ k := le_trans (le_max_left _ _) hk
  have hkM : M ≤ k := le_trans (le_max_right _ _) hk
  -- the bound `δ β^n` is `s(u)^(k-m) / 4`
  have hy : 1 / (4 * (index S u : ℝ) ^ m) * Real.exp r ^ (k * u x) =
      ((index S u ^ (k - m) : ℕ) : ℝ) / 4 := by
    rw [mul_comm k, pow_mul, ← index_eq_exp hs x u r wu]
    have hk' : k = (k - m) + m := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk', pow_add]
    push_cast
    field_simp
  rw [hy] at hA hA₀
  set t : ℕ := index S u ^ (k - m) with ht
  have tpos : (0 : ℝ) < t := by positivity
  let D : ℕ := ⌊(t : ℝ) / 4⌋₊
  have hD : (D : ℝ) ≤ t / 4 := Nat.floor_le (by positivity)
  have tB : t ≤ index S u ^ (k - B) :=
    Nat.pow_le_pow_right spos (Nat.sub_le_sub_left (le_max_left _ _) k)
  have tM : t ≤ index S u ^ (k - M) :=
    Nat.pow_le_pow_right spos (Nat.sub_le_sub_left (le_max_right _ _) k)
  have h2D : 2 * D < index S u ^ (k - B) := by
    have : (2 * D : ℝ) < t := by linarith
    have : 2 * D < t := by exact_mod_cast this
    omega
  have hDM : D < index S u ^ (k - M) := by
    have : (D : ℝ) < t := by linarith
    have : D < t := by exact_mod_cast this
    omega
  have short (P : Polynomial K) (hP : (P.natDegree : ℝ) < t / 4) : shortZ D (P : Series) :=
    ⟨P, Nat.le_floor hP.le, rfl⟩
  have zero := test k hkB g prim D h2D hDM (fun i => (A i : Series)) (A₀ : Series)
    (fun i => short (A i) (hA i)) (short A₀ hA₀) rel
  have hAz (i : ι) : A i = 0 := Polynomial.coe_eq_zero_iff.mp (zero i)
  refine ⟨hAz, ?_⟩
  have h0 : (A₀ : Series) = 0 := by
    rw [← rel]
    exact Finset.sum_eq_zero fun i _ => by rw [zero i, zero_mul]
  exact Polynomial.coe_eq_zero_iff.mp h0

end
end CandidateI.Increments
