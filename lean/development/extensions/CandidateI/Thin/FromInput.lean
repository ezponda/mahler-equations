import MahlerEquations.ArticleI.ExternalInputs
import MahlerEquations.ArticleI.MinimalSums
import CandidateI.Thin.ConsEuler
import CandidateI.Thin.ThinPhase
import CandidateI.Trace.PacketLemma
import CandidateI.Sections.ShortRelationsInputs
import ArticleOne.I4DescensoEv

/-!
# Theorem 9.2 (b), Corollary 9.5 (b) and the packets of its proof, from input (a)

In the other files of this folder these results have Lemma 3.3 (`MinimalSumsHypothesis`) as a hypothesis. Here it comes from input (a).

* `minimal_sums_of_input`: Lemma 3.3 in the form of that hypothesis.
* `theorem_9_2`: Theorem 9.2, with the three assertions.
* `corollary_9_5`: Corollary 9.5 (`steps`), with the three assertions for the same list.
* `phases_packets_of_input`: Lemma 9.7 supplies (NR), so the packets of Lemma 9.9 exist for all large `H`. They are described by pairs of points.
* `packets_of_input`: the same with the classes of the article, their diameter and separation, and properties (ii) and (iii).
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript Filter Topology

namespace CandidateI.Thin

/-- **Lemma 3.3** (`ev`), in the form of the hypothesis `MinimalSumsHypothesis`. Uses input (a). -/
theorem minimal_sums_of_input [ExternalInput.Evertse] (S : Alphabet) (hS : PrimeSet S) : MinimalSumsHypothesis S :=
  MahlerEquations.ArticleI.MinimalSums.statement_of_evertse I4Descenso.arithmetic S hS

/-- **Theorem 9.2** (Finite trace of the limiting support; label `thin`), assertions (a), (b) and (c). Uses input (a), for (b) only. As in the article, the proof gives
no effective constant in (b) or (c). -/
theorem theorem_9_2 [ExternalInput.Evertse] : Final.Theorem92 := Final.thin_of_ev minimal_sums_of_input

namespace Cons
open ArticleI.Manuscript I4Contacto I4Base.Operators Finset Final BetaI
open scoped Classical

variable {m : ℕ}

/-- **Corollary 9.5** (Several bases; label `steps`), with the three assertions. The `b_k ≥ 2` are integers, `p` is a prime, and every `b_k`
prime to `p` is a power of `c`. The `F_l` are power series without constant term with `F_l = Θ_l + ∑_k a_{l,k} F_l(z^{b_k})`, for seeds
`Θ_l`, that is, `z` or `∑ t^k χ(t) z^t` with a primitive character `χ`. For every finite list `(θ^{j_i} F_{l_i})(z^{n_i})`, where `θ = z d/dz`, there is a list of symbols that
gives it whose trace at `p` lies in `{x(c)}`, and is empty if `p` divides every `b_k`. Assertions (a), (b) and (c) of Theorem 9.2 hold for it at every
contracting place. Uses input (a), for (b) only. -/
theorem corollary_9_5 [ExternalInput.Evertse] {H : Type} [Fintype H] (b : Fin m → ℕ) (hb : ∀ k, 2 ≤ b k)
    {p : ℕ} (hp : p.Prime) (c : ℕ) (hc : ∀ k, ¬ p ∣ b k → ∃ r, b k = c ^ r)
    (θ : H → Option Label) (a : H → Fin m → K) (F : H → Series)
    (hF0 : ∀ l, PowerSeries.constantCoeff (F l) = 0)
    (hF : ∀ l, F l = basisSeed (θ l) + ∑ k, a l k • V (b k) (F l))
    {I : Type} [Fintype I] (l : I → H) (j : I → ℕ) (n : I → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ∃ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (A : I → L → RowRing S),
      p ∈ S ∧ (∀ i j, RegularOperator S (A i j)) ∧
      (∀ i, action hs (A i) = V (n i) (euler (j i) (F (l i)))) ∧
      trace A p ⊆ {Fam.xvec S c} ∧ ((∀ k, p ∣ b k) → trace A p = ∅) ∧
      ∀ (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
        (φ : K →+* I4Descenso.evaluationField v) (α : K), α ≠ 0 → ‖φ α‖ < 1 →
        ∀ y : I → I4Descenso.evaluationField v,
          (∀ i, Absolute φ (φ α) (V (n i) (euler (j i) (F (l i)))) (y i)) →
          PartA φ A α y ∧ PartB φ A α y ∧ PartC φ A α y := by
  obtain ⟨S, hs, L, A, hpS, reg, hid, tr, tr0, -⟩ := steps_printed_euler b hb hp c hc θ a F hF0 hF l j n hn
  refine ⟨S, hs, L, A, hpS, reg, hid, tr, tr0, ?_⟩
  intro E _ _ v φ α nz lt y hy
  exact theorem_9_2 S hs L I A reg p hp ((Set.finite_singleton _).subset tr) E v φ α nz lt y fun i => by rw [hid i]; exact hy i

end Cons

namespace Fam

/-- **The route of Theorem 9.2 (b)**: if `σ ≤ Δ_j²/(100(m+1))` for every family, Lemma 9.7 gives (NR) for all large `H`, and hence the packets of Lemma 9.9 without
(NR) as a hypothesis, in the form of pairs: two points `j + n`, `j' + n'` at distance at most `G` are at distance less than `ηG/50`, `q` divides `n - n'`, and they are
equal if `n` and `n'` are sums of at most `L` clean members. `Trace.PacketLemma.packet_lemma` has the classes, with their diameter and separation. Uses input (a). The threshold for `H` is not effective. -/
theorem phases_packets_of_input [ExternalInput.Evertse] (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
    (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)
    {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ}
    (hN : 0 < N) {τ ν κ : ℕ → ℝ} (hF : FamChoice S T pS xt c N τ ν κ) {q : ℕ} (hq : 0 < q)
    {J : ℝ} (hJ : 0 < J) {σ η : ℝ} {L : ℕ} (hσ : 0 < σ)
    (hσΔ : ∀ j < N, σ ≤ (1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)) ^ 2 /
      (100 * (((g + 1 : ℕ) : ℝ) + 1)))
    (hη : 0 < η) (hη' : η < 1 / 10) (hNL : (400 * (4 * L + 1) * q / η) ^ 2 ≤ N) :
    ∀ᶠ H : ℝ in atTop,
      ∃ P : Finset ℕ, (∀ j ∈ P, (j : ℝ) ≤ H) ∧
        9 / (672 * q * ⌈200 * Real.pi * q / η⌉₊) * H / scaleG H ≤ (P.card : ℝ) ∧
        ∀ j ∈ P, ∀ j' ∈ P, ∀ n ∈ Sums (wit S T J H) L, ∀ n' ∈ Sums (wit S T J H) L,
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
          |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
            (q : ℤ) ∣ (n : ℤ) - n' ∧
            (n ∈ Sums (clean S T pS q c J H) L → n' ∈ Sums (clean S T pS q c J H) L →
              j + n = j' + n') :=
  phases_packets_ev S hS hT pS xt htr (minimal_sums_of_input S hS) hc hN hF hq hJ hσ hσΔ hη hη' hNL

open CandidateI.Trace.PrintedFamilies CandidateI.Trace.PacketLemma in
/-- **Lemmas 9.7, 9.8 and 9.9 together, for the families of Lemma 9.6.** If `0 < σ ≤ Δ_j²/(100(m+1))` for every family, `0 < η < 1/10` and
`N ≥ (400(4L+1)q/η)²`, then for all large `H` there is `ℰ ⊂ [0, H]` with `|ℰ| ≥ c₀ H/G`, `c₀ = 9/(672 q ⌈200πq/η⌉)`, such that for the classes (packets) of the relation
on `(ℰ + 𝒯_L) ∩ [0, 2JH]` generated by `|a - a'| ≤ G`:
(i) two elements of one packet are at distance less than `ηG/50`, and elements of distinct packets at distance greater than `G`;
(ii) if `j + n` and `j' + n'` lie in one packet, then `n ≡ n' (mod q)`;
(iii) each packet has at most one element of `ℰ + 𝒯_L^cl`.
Condition (NR) is not a hypothesis. Uses input (a), through Lemma 9.7. The threshold for `H` is not effective. -/
theorem packets_of_input [ExternalInput.Evertse] {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
    (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt) {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ}
    {τ ν κ : ℕ → ℝ} (h : PrintedChoice S T pS xt c N τ ν κ) {L q : ℕ} (hq : 0 < q) {J σ η : ℝ} (hJ : 0 < J) (hσ : 0 < σ)
    (hσΔ : ∀ j < N, σ ≤ (1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i)) ^ 2 / (100 * (((g + 1 : ℕ) : ℝ) + 1)))
    (hη : 0 < η) (hη' : η < 1 / 10) (hNL : (400 * (4 * L + 1) * q / η) ^ 2 ≤ N) :
    ∀ᶠ H : ℝ in atTop, ∃ P : Finset ℕ, (∀ j ∈ P, (j : ℝ) ≤ H) ∧
      9 / (672 * q * ⌈200 * Real.pi * q / η⌉₊) * H / scaleG H ≤ (P.card : ℝ) ∧
      (∀ a ∈ points S T J H L P, ∀ a' ∈ points S T J H L P,
        (SamePacket S T J H L P a a' → |a - a'| < η * scaleG H / 50) ∧
        (¬ SamePacket S T J H L P a a' → (scaleG H : ℝ) < |a - a'|)) ∧
      (∀ j ∈ P, ∀ j' ∈ P, ∀ n ∈ Sums (wit S T J H) L, ∀ n' ∈ Sums (wit S T J H) L,
        ((j + n : ℕ) : ℝ) ∈ points S T J H L P → ((j' + n' : ℕ) : ℝ) ∈ points S T J H L P →
        SamePacket S T J H L P ((j + n : ℕ) : ℝ) ((j' + n' : ℕ) : ℝ) → (n : ℤ) ≡ n' [ZMOD q]) ∧
      (∀ j ∈ P, ∀ j' ∈ P, ∀ n ∈ Sums (clean S T pS q c J H) L, ∀ n' ∈ Sums (clean S T pS q c J H) L,
        ((j + n : ℕ) : ℝ) ∈ points S T J H L P → ((j' + n' : ℕ) : ℝ) ∈ points S T J H L P →
        SamePacket S T J H L P ((j + n : ℕ) : ℝ) ((j' + n' : ℕ) : ℝ) → j + n = j' + n') := by
  have hF := famChoice_of_printed S hS hT pS xt htr h
  have nr : ∀ᶠ H : ℝ in atTop, ∀ j : Fin N,
      NRAt σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H)) := by
    rw [Filter.eventually_all]
    intro j
    exact (Sections.lemma_9_7 hS hT pS xt htr hc h j.isLt σ hσ (hσΔ j j.isLt)).mono fun H hH =>
      (Sections.noShortRelations_iff _ _ _).1 hH
  filter_upwards [phaseConclusion_of_families S hS hT pS xt htr hc hF q hJ hσ, nr,
    packet_lemma S T pS (c := c) (J := J) hσ hq hη hη' hNL] with H h1 h2 h3
  obtain ⟨θ, hθ⟩ := h1 h2 (1 / (3 * q * (scaleG H : ℝ)) - 1 / q)
  exact h3 θ hθ

end Fam

end CandidateI.Thin
