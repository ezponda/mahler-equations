import CandidateI.Thin.ConsSteps

/-!
# Remark 9.4 (`thinscope`), point (2), for supports with two bases

Article I, `thin.tex`, Remark `thinscope` (2): if every supported dilation is `s = w b^r b'^k`
with `w` in a finite set of positive integers, `r, k ∈ ℕ` and two bases `b, b' ≥ 2`, then for a
prime `ℓ ∣ b` the trace at `ℓ` lies in `{x(b')}`, and it is empty if `ℓ ∣ b'` or if there is a
single base (`trace_two_bases`, `trace_one_base`; from `ConsSteps.trace_steps`). In particular
some prime of `S` has a finite trace (`exists_finite_trace_two_bases`), so Theorem `thin` applies.
The trace depends only on the symbols `A` of the list (through `listSupport A`); the statements
are for any list of symbols with this support.
Not covered: that the hypothesis of Theorem A(1) (`dim_ℚ ΣL(P_i) ≤ 2`) gives symbols whose
supported dilations have this form (the support analysis in the proof of Corollary
`twodirections`, which the Lean proof of A(1) does not use). `Scope2` and `Scope3` prove from that
hypothesis, without this form, that the trace at some prime has at most one point. Points (1) and (3) are in
`CandidateI.Thin.TraceFace`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto Finset CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Thin.Scope
noncomputable section

variable {S : Alphabet}

/-- **Remark 9.4 (2), two bases**: the trace at a prime `ℓ ∣ b` lies in `{x(b')}`, and is empty
if `ℓ ∣ b'`. -/
theorem trace_two_bases (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {b b' : ℕ} (hb : 2 ≤ b) (hb' : 2 ≤ b') {ℓ : ℕ} (hℓ : ℓ ∈ S) (hℓb : ℓ ∣ b)
    (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ r k : ℕ, t = f * b ^ r * b' ^ k) :
    trace A ℓ ⊆ {Fam.xvec S b'} ∧ (ℓ ∣ b' → trace A ℓ = ∅) := by
  have hbb : ∀ i, 2 ≤ (![b, b'] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i
    · simpa using hb
    · simpa using hb'
  have hc : ∀ i, ¬ ℓ ∣ (![b, b'] : Fin 2 → ℕ) i → ∃ e, (![b, b'] : Fin 2 → ℕ) i = b' ^ e := by
    intro i hi
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero] at hi
      exact absurd hℓb hi
    · exact ⟨1, by simp⟩
  have hA' : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ k : Fin 2 → ℕ,
      t = (∏ i, (![b, b'] : Fin 2 → ℕ) i ^ k i) * f := by
    intro t ht
    obtain ⟨f, hf, r, k, rfl⟩ := hA t ht
    refine ⟨f, hf, ![r, k], ?_⟩
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  obtain ⟨h1, h2⟩ := CandidateI.Thin.Cons.trace_steps hs A ![b, b'] hbb hℓ b' hc F hF hA'
  refine ⟨h1, fun hℓb' => h2 fun i => ?_⟩
  fin_cases i
  · simpa using hℓb
  · simpa using hℓb'

/-- **Remark 9.4 (2), one base**: the trace at a prime `ℓ ∣ b` is empty. -/
theorem trace_one_base (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {b : ℕ} (hb : 2 ≤ b) {ℓ : ℕ} (hℓ : ℓ ∈ S) (hℓb : ℓ ∣ b)
    (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ r : ℕ, t = f * b ^ r) :
    trace A ℓ = ∅ := by
  refine (trace_two_bases hs A hb hb hℓ hℓb F hF fun t ht => ?_).2 hℓb
  obtain ⟨f, hf, r, rfl⟩ := hA t ht
  exact ⟨f, hf, r, 0, by rw [pow_zero, mul_one]⟩

/-- **Remark 9.4 (2), conclusion**: if `b` has its prime factors in `S`, the prime `ℓ = minFac b`
of `S` has a finite trace, so the list is in the case of Theorem `thin`. -/
theorem exists_finite_trace_two_bases (hs : PrimeSet S) {L : Labels} {I : Type}
    (A : I → L → RowRing S) {b b' : ℕ} (hb : 2 ≤ b) (hb' : 2 ≤ b')
    (hbS : b.primeFactors ⊆ S) (F : Finset ℕ) (hF : ∀ f ∈ F, f ≠ 0)
    (hA : ∀ t ∈ listSupport A, ∃ f ∈ F, ∃ r k : ℕ, t = f * b ^ r * b' ^ k) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∈ S ∧ trace A ℓ ⊆ {Fam.xvec S b'} ∧ (trace A ℓ).Finite := by
  have hℓp : b.minFac.Prime := Nat.minFac_prime (by omega)
  have hℓS : b.minFac ∈ S :=
    hbS (Nat.mem_primeFactors.mpr ⟨hℓp, Nat.minFac_dvd b, by omega⟩)
  have h := (trace_two_bases hs A hb hb' hℓS (Nat.minFac_dvd b) F hF hA).1
  exact ⟨b.minFac, hℓp, hℓS, h, (Set.finite_singleton _).subset h⟩

end
end CandidateI.Thin.Scope
