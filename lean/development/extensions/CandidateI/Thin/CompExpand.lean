import Mathlib

/-!
# Lemma `thincomp`(iii): expanding the differences

Article I, proof of Lemma `thincomp`(iii) (`papers/I/thin.tex`): "Expanding the product into
monomials `∏_i F_i^{μ_i}`, each with `|μ_i| ≤ d`". Factors are indexed by pairs `(i, ρ)`
(`F i ρ` is the entry `ρ` of `F_{i+1}`, so `F 0 = F_1`); a monomial is the product over a multiset
of pairs, and `spanM F b` is the span of the monomials with at most `b i` factors of index `i`.

* `mul_mem_spanM`: `F i ρ · spanM b ⊂ spanM (b + δ_i)`.
* `diff_prod_mem`: `∏_{(i,ρ) ∈ t} (F i ρ − F 0 ρ) ∈ spanM b` when `b i ≥ #{i-factors of t}` for
  `i ≠ 0` and `b 0 ≥ |t|` (`= Σ_i |λ_i|`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

variable {K : Type*} [Field K] {S : Type*} [CommRing S] [Algebra K S] {k r : ℕ}

/-- The monomial of a multiset of pairs. -/
def monoM (F : Fin k → Fin r → S) (s : Multiset (Fin k × Fin r)) : S :=
  (s.map fun p => F p.1 p.2).prod

/-- The number of factors of index `i`. -/
def cnt (s : Multiset (Fin k × Fin r)) (i : Fin k) : ℕ :=
  (s.filter fun p => p.1 = i).card

/-- The span of the monomials with at most `b i` factors of index `i`. -/
def spanM (F : Fin k → Fin r → S) (b : Fin k → ℕ) : Submodule K S :=
  Submodule.span K {x | ∃ s : Multiset (Fin k × Fin r), (∀ i, cnt s i ≤ b i) ∧ x = monoM F s}

theorem spanM_mono (F : Fin k → Fin r → S) {b b' : Fin k → ℕ} (h : ∀ i, b i ≤ b' i) :
    spanM (K := K) F b ≤ spanM F b' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨s, fun i => (hs i).trans (h i), rfl⟩

theorem cnt_cons (s : Multiset (Fin k × Fin r)) (p : Fin k × Fin r) (i : Fin k) :
    cnt (p ::ₘ s) i = cnt s i + if p.1 = i then 1 else 0 := by
  unfold cnt
  rw [Multiset.filter_cons, Multiset.card_add]
  split_ifs <;> simp [add_comm]

theorem mul_mem_spanM (F : Fin k → Fin r → S) (i : Fin k) (ρ : Fin r) {b : Fin k → ℕ} {x : S}
    (hx : x ∈ spanM (K := K) F b) :
    F i ρ * x ∈ spanM (K := K) F (fun i' => b i' + if i = i' then 1 else 0) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    refine Submodule.subset_span ⟨(i, ρ) ::ₘ s, fun i' => ?_, ?_⟩
    · rw [cnt_cons]
      exact Nat.add_le_add_right (hs i') _
    · unfold monoM
      rw [Multiset.map_cons, Multiset.prod_cons]
  | zero =>
    rw [mul_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [mul_add]
    exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ c hy

/-- The bound of a product of differences. -/
def bdiff (t : Multiset (Fin k × Fin r)) (i : Fin k) : ℕ :=
  cnt t i + if (i : ℕ) = 0 then Multiset.card t else 0

theorem diff_prod_mem_bdiff (hk : 0 < k) (F : Fin k → Fin r → S) :
    ∀ t : Multiset (Fin k × Fin r),
      (t.map fun p => F p.1 p.2 - F ⟨0, hk⟩ p.2).prod ∈ spanM (K := K) F (bdiff t) := by
  intro t
  induction t using Multiset.induction_on with
  | empty =>
    refine Submodule.subset_span ⟨0, fun i => by simp [cnt], ?_⟩
    simp [monoM]
  | cons p t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul]
    have hle1 : ∀ i', bdiff t i' + (if p.1 = i' then 1 else 0) ≤ bdiff (p ::ₘ t) i' := by
      intro i'
      unfold bdiff
      rw [cnt_cons, Multiset.card_cons]
      split_ifs <;> omega
    have hle2 : ∀ i', bdiff t i' + (if (⟨0, hk⟩ : Fin k) = i' then 1 else 0) ≤
        bdiff (p ::ₘ t) i' := by
      intro i'
      unfold bdiff
      rw [cnt_cons, Multiset.card_cons]
      by_cases h0 : (i' : ℕ) = 0
      · have : (⟨0, hk⟩ : Fin k) = i' := Fin.ext h0.symm
        rw [ite_eq_left this, ite_eq_left h0, ite_eq_left h0]
        split_ifs <;> omega
      · have : (⟨0, hk⟩ : Fin k) ≠ i' := fun h => h0 (by rw [← h])
        rw [ite_eq_right this, ite_eq_right h0, ite_eq_right h0]
        split_ifs <;> omega
    exact Submodule.sub_mem _ (spanM_mono F hle1 (mul_mem_spanM F p.1 p.2 ih))
      (spanM_mono F hle2 (mul_mem_spanM F ⟨0, hk⟩ p.2 ih))

/-- **Expansion**: a product of at most `d` differences `F_{i,ρ} − F_{1,ρ}` with `i ≠ 1` is a
combination of monomials with at most `d` factors of each index. -/
theorem diff_prod_mem (hk : 0 < k) (F : Fin k → Fin r → S) {d : ℕ} (t : Multiset (Fin k × Fin r))
    (ht0 : ∀ p ∈ t, (p.1 : ℕ) ≠ 0) (htd : Multiset.card t ≤ d) :
    (t.map fun p => F p.1 p.2 - F ⟨0, hk⟩ p.2).prod ∈ spanM (K := K) F (fun _ => d) := by
  refine spanM_mono F (fun i => ?_) (diff_prod_mem_bdiff hk F t)
  unfold bdiff cnt
  have hc : (t.filter fun p => p.1 = i).card ≤ Multiset.card t :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  by_cases h0 : (i : ℕ) = 0
  · rw [ite_eq_left h0]
    have : (t.filter fun p => p.1 = i) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro p hp hpi
      exact ht0 p hp (by rw [hpi]; exact h0)
    rw [this, Multiset.card_zero]
    omega
  · rw [ite_eq_right h0]
    omega

end CandidateI.Thin.Comp
