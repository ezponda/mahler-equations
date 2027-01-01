import CandidateI.Trace.Cones
import CandidateI.Thin.TraceChoice
import CandidateI.Thin.ConsInv
import CandidateI.Thin.ConsIdent
import ArticleOne.I4BaseOperatorJets

/-!
# The lists `(θ^j F_{B_i})(z^n)` and their limiting support

Article I, `thin.tex`, the paragraph after Theorem 9.2: for a finite list of functions
`(θ^j F_{B_i})(z^n)`, `n ≥ 1`, the limiting support is the union of the limiting supports of the
`F_{B_i}` used in that list, so Theorem 9.2 applies under the same trace hypothesis.

`exists_symbols` gives regular symbols of the list over a larger alphabet, with the support of
each entry; the limiting support of the list is the printed union, and `finite_trace` is the consequence.
No external input is used.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto Finset MvPolynomial I4Base.Operators
open CandidateI.Thin CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Trace.JetList
noncomputable section

variable {S : Alphabet} {L : Labels}

/-- The support of a list is the union of the supports of its members. -/
theorem support_iUnion {T : Type} (A : T → L → RowRing S) :
    listSupport A = ⋃ t, listSupport (fun _ : Unit => A t) := by
  ext s
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨t, k, a, h, e⟩
    exact ⟨t, (), k, a, h, e⟩
  · rintro ⟨t, _, k, a, h, e⟩
    exact ⟨t, k, a, h, e⟩

/-- `θ^j` multiplies each coefficient by a nonzero number and reindexes the seeds: the support
does not change. -/
theorem support_euler (hs : PrimeSet S) {T : Type} [Fintype T] (A : T → L → RowRing S)
    (j : T → ℕ) (t : T) :
    listSupport (fun _ : Unit => transformedRows A j t) = listSupport (fun _ : Unit => A t) := by
  have key : ∀ (k : L) (a : S →₀ ℕ),
      MvPowerSeries.coeff a (transformedRows A j t (labelEmbedding L j t k)) ≠ 0 ↔
        MvPowerSeries.coeff a (A t k) ≠ 0 := by
    intro k a
    rw [transformedRows_at, coeffEulerRow, mul_ne_zero_iff]
    have h : (index S a : K) ^ j t ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (indexPos hs a).ne')
    exact ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩
  ext s
  constructor
  · rintro ⟨_, k, a, h, e⟩
    by_cases hk : ∃ k' : L, labelEmbedding L j t k' = k
    · obtain ⟨k', rfl⟩ := hk
      exact ⟨(), k', a, (key k' a).mp h, e⟩
    · refine absurd ?_ h
      change MvPowerSeries.coeff a (transformedRows A j t k) = 0
      rw [transformedRows, dite_eq_right hk, map_zero]
  · rintro ⟨_, k, a, h, e⟩
    exact ⟨(), labelEmbedding L j t k, a, (key k a).mpr h, e⟩

/-- Multiplication by `X^u` multiplies the support by `s(u)`. -/
theorem support_monomial (u : S →₀ ℕ) (B : L → RowRing S) :
    listSupport (fun _ : Unit => fun k => MvPowerSeries.monomial u (1 : K) * B k) =
      (fun r => index S u * r) '' listSupport (fun _ : Unit => B) := by
  ext s
  constructor
  · rintro ⟨_, k, a, h, rfl⟩
    have h' : MvPowerSeries.coeff a (MvPowerSeries.monomial u (1 : K) * B k) ≠ 0 := h
    rw [MvPowerSeries.coeff_monomial_mul] at h'
    split_ifs at h' with hu
    · refine ⟨index S (a - u), ⟨(), k, a - u, ?_, rfl⟩, ?_⟩
      · simpa using h'
      · change index S u * index S (a - u) = index S a
        rw [← indexAdd, add_tsub_cancel_of_le hu]
    · exact absurd rfl h'
  · rintro ⟨_, ⟨_, k, a, h, rfl⟩, rfl⟩
    refine ⟨(), k, u + a, ?_, (indexAdd u a).symm⟩
    change MvPowerSeries.coeff (u + a) (MvPowerSeries.monomial u (1 : K) * B k) ≠ 0
    rw [MvPowerSeries.coeff_add_monomial_mul, one_mul]
    exact h

/-- **Symbols of the list `(θ^{j_t} F_{B_{i(t)}})(z^{n_t})`**: regular symbols over an alphabet
containing `S`; the support of the entry `t` is `n_t` times the support of `B_{i(t)}`, and the
limiting support of the list is the union of the limiting supports of the `F_{B_i}` used in it
(with the symbols `B_i` read in the larger alphabet). -/
theorem exists_symbols (hs : PrimeSet S) {I : Type} (B : I → L → RowRing S)
    (reg : ∀ i k, RegularOperator S (B i k)) {T : Type} [Fintype T] (i : T → I) (j n : T → ℕ)
    (hn : ∀ t, 1 ≤ n t) :
    ∃ (U : Alphabet) (hU : PrimeSet U) (incl : S ⊆ U) (M : Labels) (A : T → M → RowRing U),
      (∀ t k, RegularOperator U (A t k)) ∧
      (∀ t, action hU (A t) = V (n t) (euler (j t) (action hs (B (i t))))) ∧
      (∀ t, listSupport (fun _ : Unit => A t) =
        (fun r => n t * r) '' listSupport (fun _ : Unit => B (i t))) ∧
      limitingSupport A = ⋃ t, limitingSupport (fun _ : Unit => widenList incl B (i t)) := by
  set U : Alphabet := S ∪ Finset.univ.biUnion (fun t => (n t).primeFactors) with hUdef
  have hU : PrimeSet U := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq | hq
    · exact hs q hq
    · obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.mp hq
      exact Nat.prime_of_mem_primeFactors ht
  have incl : S ⊆ U := Finset.subset_union_left
  have hnU : ∀ t, ∃ x : U →₀ ℕ, index U x = n t := fun t =>
    indexCovers hU (hn t) fun q hq => Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨t, Finset.mem_univ _, hq⟩)
  choose u hu using hnU
  set C : T → L → RowRing U := fun t => widenList incl B (i t) with hC
  have regC : ∀ t k, RegularOperator U (C t k) := fun t k => widen_regular incl reg (i t) k
  have regD := transformedRows_regular C regC j
  have sC : ∀ t, listSupport (fun _ : Unit => C t) = listSupport (fun _ : Unit => B (i t)) :=
    fun t => widen_support incl (fun _ : Unit => B (i t))
  have sA : ∀ t, listSupport (fun _ : Unit => fun k =>
      MvPowerSeries.monomial (u t) (1 : K) * transformedRows C j t k) =
        (fun r => n t * r) '' listSupport (fun _ : Unit => B (i t)) := by
    intro t
    rw [support_monomial, support_euler hU, sC, hu]
  refine ⟨U, hU, incl, transformedLabels L j,
    fun t k => MvPowerSeries.monomial (u t) (1 : K) * transformedRows C j t k, ?_, ?_, sA, ?_⟩
  · intro t k
    obtain ⟨N, D, h1, h2⟩ := regD t k
    refine ⟨MvPolynomial.monomial (u t) 1 * N, D, h1, ?_⟩
    rw [mul_left_comm, h2, MvPolynomial.coe_mul, MvPolynomial.coe_monomial]
  · intro t
    rw [← Cons.V_action hU (transformedRows C j t) (u t) (hu t), ← actionEuler hU C j t]
    congr 2
    exact widen_action incl hs hU reg (i t)
  · have h1 : limitingSupport (fun t => fun k =>
        MvPowerSeries.monomial (u t) (1 : K) * transformedRows C j t k) =
        ⋃ t, limitingSupport (fun _ : Unit => fun k =>
          MvPowerSeries.monomial (u t) (1 : K) * transformedRows C j t k) := by
      rw [limitingSupport_eq, support_iUnion]
      have h2 := Cones.limSupport_biUnion (S := U) (Finset.univ : Finset T) fun t =>
        listSupport (fun _ : Unit => fun k =>
          MvPowerSeries.monomial (u t) (1 : K) * transformedRows C j t k)
      simp only [Finset.mem_univ, Set.iUnion_true] at h2
      rw [h2]
      refine Set.iUnion_congr fun t => ?_
      rw [limitingSupport_eq]
    rw [h1]
    refine Set.iUnion_congr fun t => ?_
    rw [Cons.limitingSupport_monomial hU (u t) (fun _ : Unit => transformedRows C j t),
      limitingSupport_eq, support_euler hU, limitingSupport_eq]

/-- **The same trace hypothesis**: if the trace at `p` of the list `(B_i)` is finite, then so is
the trace at `p` of every list of symbols of functions `(θ^j F_{B_i})(z^n)` as above. -/
theorem finite_trace (hs : PrimeSet S) {I : Type} (B : I → L → RowRing S) {p : ℕ}
    (fin : (trace B p).Finite) {U : Alphabet} (incl : S ⊆ U) {M : Labels}
    {T : Type} (i : T → I) (A : T → M → RowRing U)
    (h : limitingSupport A = ⋃ t, limitingSupport (fun _ : Unit => widenList incl B (i t))) :
    (trace A p).Finite := by
  refine (fin.image (Fam.extZero (S := S) (S' := U))).subset ?_
  rw [← Choice.trace_widen hs incl B p]
  rintro x ⟨hx, h0⟩
  refine ⟨?_, h0⟩
  rw [h] at hx
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
  rw [limitingSupport_eq] at ht
  refine Fam.limSupport_mono U ?_ ht
  rintro s ⟨_, k, a, hk, e⟩
  rw [← widen_support incl B]
  exact ⟨i t, k, a, hk, e⟩

end
end CandidateI.Trace.JetList
