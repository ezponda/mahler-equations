import CandidateI.Thin.TraceScope2
import CandidateI.Directions

/-!
# Remark 9.4 (`thinscope`) (2) and the abstract: the hypothesis of Theorem A(1) gives a finite trace

Article I, abstract: "The second case contains all lists whose equations have exponent
differences spanning at most two dimensions, whatever the number of primes." For normalized
solutions `f_i` of `P_i(V) f_i = R_i` (`R_i` allowed, `P_i ≠ 0`) with `dim_ℚ ΣL(P_i) ≤ 2`,
there are an alphabet `T ⊇ S`, labels and regular symbols `B_i` with `f_i = F_{B_i}` and a prime
`p` at which the trace has at most one point (`exists_trace_point_of_A1`), so it is finite
(`exists_finite_trace_of_A1`). Symbols used: the effective normal-form data
of `CandidateI.A1.effectiveDataOf` on the prefix data of `CandidateI.A1.prefixOf`, put on the
union of their labels; their common denominator `∏ Q_i` (normalized) divides `∏ P_i` widened, so
its exponents span at most two dimensions (`CandidateI.A1.dim_le_of_dvd`, Proposition `diffspan`),
and `Scope2.exists_trace_point_of_dim` applies. Stated for these symbols (existence), not for
every `B` with `f_i = F_{B_i}`; `TraceChoice` gives the same prime for every choice of symbols.
Difference: one alphabet `S` for all the equations; the conclusion does not say that `T` contains the
primes of the conductors of the labels, which plays no part in the trace.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open ArticleI ArticleI.Manuscript I4Contacto Finset MvPolynomial I4Base.Operators
open CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Thin.Scope3
noncomputable section

variable {S : Alphabet} {I : Type} [Fintype I]

/-- **The hypothesis of Theorem A(1) gives symbols whose trace at some prime has at most one point.** -/
theorem exists_trace_point_of_A1 (hs : PrimeSet S) (P : I → MvPolynomial S K)
    (hP : ∀ i, P i ≠ 0) {f : I → Series} (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (CandidateI.Width.diffSpace P) ≤ 2) :
    ∃ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      S ⊆ T ∧ (∀ i j, RegularOperator T (B i j)) ∧ (∀ i, f i = action hT (B i)) ∧
      ∃ p : ℕ, p.Prime ∧ (trace B p).Subsingleton := by
  choose pre hpre using fun i => CandidateI.A1.prefixOf hs (hP i) (hz i) (hr i)
  obtain ⟨T, sub, hT, a, -, ha⟩ := CandidateI.A1.effectiveDataOf hs pre hz
  let L : Labels := univ.biUnion fun i => (a i).L
  let B : I → L → RowRing T := fun i j =>
    if h : j.val ∈ (a i).L then (a i).U ⟨j.val, h⟩ else 0
  let N' : I → L → MvPolynomial T K := fun i j =>
    if h : j.val ∈ (a i).L then (a i).N ⟨j.val, h⟩ else 0
  have rowB : ∀ i j, ((a i).Q : RowRing T) * B i j = N' i j := by
    intro i j
    by_cases h : j.val ∈ (a i).L
    · simp only [B, N', h, ↓reduceDIte]
      exact (a i).row _
    · simp only [B, N', h, ↓reduceDIte, mul_zero, MvPolynomial.coe_zero]
  have hQ0 : ∀ i, (a i).Q ≠ 0 := fun i h => (a i).unit (by rw [h, map_zero])
  -- the identification `f_i = F_{B_i}`
  have hid : ∀ i, f i = action hT (B i) := by
    intro i
    refine ArticleI.uniqueness hT (hQ0 i) (by rw [hz i, action_zero]) ?_
    rw [(a i).eq, action_clear hT (B i) (a i).Q (N' i) (rowB i)]
    unfold expression
    let G : Option Label → Series := fun x =>
      if h : x ∈ (a i).L then applyOp T ((a i).N ⟨x, h⟩) (basisSeed x) else 0
    have h1 : ∑ j : (a i).L, applyOp T ((a i).N j) (basisSeed j.val) = ∑ x ∈ (a i).L, G x := by
      rw [← Finset.sum_coe_sort (a i).L G]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [G, j.2]
    have h2 : ∑ j : L, applyOp T (N' i j) (basisSeed j.val) = ∑ x ∈ L, G x := by
      rw [← Finset.sum_coe_sort L G]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j.val ∈ (a i).L
      · simp [G, N', h]
      · simp [G, N', h, opZero]
    rw [h1, h2]
    refine Finset.sum_subset (fun x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩) ?_
    intro x _ hx
    simp [G, hx]
  -- the common denominator
  set c : K := MvPolynomial.constantCoeff (∏ i, (a i).Q) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (a i).unit
  set Q : MvPolynomial T K := MvPolynomial.C c⁻¹ * ∏ i, (a i).Q with hQdef
  have one : MvPolynomial.constantCoeff Q = 1 := by
    rw [hQdef, map_mul, MvPolynomial.constantCoeff_C, ← hc, inv_mul_cancel₀ hc0]
  have num : ∀ i j, ∃ N : MvPolynomial T K, (Q : RowRing T) * B i j = N := by
    intro i j
    refine ⟨MvPolynomial.C c⁻¹ * (∏ k ∈ univ.erase i, (a k).Q) * N' i j, ?_⟩
    rw [hQdef, ← Finset.mul_prod_erase univ (fun k => (a k).Q) (mem_univ i)]
    simp only [MvPolynomial.coe_mul]
    rw [← rowB i j]
    ring
  have reg : ∀ i j, RegularOperator T (B i j) := fun i j => by
    obtain ⟨N, hN⟩ := num i j
    exact ⟨N, Q, one, hN⟩
  have hdvdQ : Q ∣ ∏ i, widen sub (P i) := by
    have h1 : (∏ i, (a i).Q) ∣ ∏ i, widen sub (P i) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by rw [ha i]; exact map_dvd (widen sub) (hpre i)
    rw [hQdef]
    exact (IsUnit.mul_left_dvd (IsUnit.map MvPolynomial.C
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hc0)))).mpr h1
  have hdim := CandidateI.A1.dim_le_of_dvd P hP sub (fun _ : Unit => Q) (fun _ => hdvdQ)
    (fun _ => by rw [one]; exact one_ne_zero)
  have hU : (univ.biUnion fun _ : Unit => Q.support) = Q.support := by simp
  rw [hU] at hdim
  have hd2 : Module.finrank ℚ (Submodule.span ℚ
      (CandidateI.Width.vec '' (Q.support : Set (T →₀ ℕ)))) ≤ 2 := le_trans hdim hd
  obtain ⟨p, hp, hfin⟩ := CandidateI.Thin.Scope2.exists_trace_point_of_dim hT B Q one num hd2
  exact ⟨T, hT, L, B, sub, reg, hid, p, hp, hfin⟩

/-- **The hypothesis of Theorem A(1) gives symbols with a finite trace.** -/
theorem exists_finite_trace_of_A1 (hs : PrimeSet S) (P : I → MvPolynomial S K)
    (hP : ∀ i, P i ≠ 0) {f : I → Series} (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (CandidateI.Width.diffSpace P) ≤ 2) :
    ∃ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T),
      S ⊆ T ∧ (∀ i j, RegularOperator T (B i j)) ∧ (∀ i, f i = action hT (B i)) ∧
      ∃ p : ℕ, p.Prime ∧ (trace B p).Finite := by
  obtain ⟨T, hT, L, B, sub, reg, hid, p, hp, h⟩ := exists_trace_point_of_A1 hs P hP hz hr hd
  exact ⟨T, hT, L, B, sub, reg, hid, p, hp, h.finite⟩

end
end CandidateI.Thin.Scope3
