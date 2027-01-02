import CandidateI.Thin.CompExpand

/-!
# Lemma `thincomp`(iii): monomials as words of `k` operators

Article I, proof of Lemma `thincomp`(iii) (`papers/I/thin.tex`). The operator index of the printed
set `𝒪` is `(i, μ)` with `|μ| ≤ d` (`Expo r d`), acting through `F_i^μ` (`Fop`). A monomial with
at most `d` factors of each index `i` is the product of the word
`(1, μ_1)(2, μ_2) ⋯ (k, μ_k)` of length `k` (`monoM_eq_word`), so `spanM F d` lies in the span of
the products of words of length `k` (`spanM_le_words`); with `diff_prod_mem` this is the input
`hD` of `thincomp_iii_abstract` for `D_λ = ∏_{i ≥ 2}(F_i − F_1)^{λ_i}`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

variable {S : Type*} [CommRing S] {k r : ℕ}

/-- Exponents `μ ∈ ℕ^r` with `|μ| ≤ d`. -/
abbrev Expo (r d : ℕ) := {μ : Fin r → Fin (d + 1) // ∑ ρ, (μ ρ : ℕ) ≤ d}

/-- The series `F_{i+1}^μ` of the operator index `(i, μ)`. -/
def Fop {d : ℕ} (F : Fin k → Fin r → S) (o : Fin k × Expo r d) : S :=
  ∏ ρ, F o.1 ρ ^ (o.2.1 ρ : ℕ)

theorem sum_count_eq_cnt (s : Multiset (Fin k × Fin r)) (i : Fin k) :
    ∑ ρ, s.count (i, ρ) = cnt s i := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [cnt]
  | cons p s ih =>
    rw [cnt_cons, ← ih]
    simp only [Multiset.count_cons, Finset.sum_add_distrib]
    congr 1
    by_cases h : p.1 = i
    · rw [ite_eq_left h]
      rw [Finset.sum_eq_single p.2]
      · simp [← h]
      · intro b _ hb
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro hb'
        exact hb (by rw [← hb'])
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun ρ _ => ?_
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hρ
      exact h (by rw [← hρ])

theorem count_le_cnt (s : Multiset (Fin k × Fin r)) (i : Fin k) (ρ : Fin r) :
    s.count (i, ρ) ≤ cnt s i := by
  rw [← sum_count_eq_cnt]
  exact Finset.single_le_sum (f := fun ρ => s.count (i, ρ)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ρ)

/-- The exponent of index `i` of a monomial. -/
def expoOf {d : ℕ} (s : Multiset (Fin k × Fin r)) (hs : ∀ i, cnt s i ≤ d) (i : Fin k) :
    Expo r d :=
  ⟨fun ρ => ⟨s.count (i, ρ), Nat.lt_succ_of_le ((count_le_cnt s i ρ).trans (hs i))⟩, by
    simp only
    rw [sum_count_eq_cnt]
    exact hs i⟩

theorem monoM_eq_prod_count (F : Fin k → Fin r → S) (s : Multiset (Fin k × Fin r)) :
    monoM F s = ∏ i, ∏ ρ, F i ρ ^ s.count (i, ρ) := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp [monoM]
  | cons p s ih =>
    have h1 : monoM F (p ::ₘ s) = F p.1 p.2 * monoM F s := by
      unfold monoM
      rw [Multiset.map_cons, Multiset.prod_cons]
    rw [h1, ih]
    simp only [Multiset.count_cons, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single p.1]
    · rw [Finset.prod_eq_single p.2]
      · simp
      · intro b _ hb
        have : (p.1, b) ≠ p := fun h => hb (by rw [← h])
        rw [ite_eq_right this, pow_zero]
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    · intro b _ hb
      refine Finset.prod_eq_one fun ρ _ => ?_
      have : (b, ρ) ≠ p := fun h => hb (by rw [← h])
      rw [ite_eq_right this, pow_zero]
    · intro h'
      exact absurd (Finset.mem_univ _) h'

theorem monoM_eq_word {d : ℕ} (F : Fin k → Fin r → S) (s : Multiset (Fin k × Fin r))
    (hs : ∀ i, cnt s i ≤ d) :
    monoM F s = ((List.ofFn fun i => (i, expoOf s hs i)).map (Fop F)).prod := by
  rw [List.map_ofFn, List.prod_ofFn, monoM_eq_prod_count]
  rfl

theorem spanM_le_words {K : Type*} [Field K] [Algebra K S] {d : ℕ} (F : Fin k → Fin r → S) :
    spanM (K := K) F (fun _ => d) ≤ Submodule.span K
      {y | ∃ w : List (Fin k × Expo r d), w.length = k ∧ y = (w.map (Fop F)).prod} := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨_, List.length_ofFn, monoM_eq_word F s hs⟩

end CandidateI.Thin.Comp
