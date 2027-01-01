import CandidateI.Sections.InfiniteTrace
import CandidateI.EquivCL

/-!
# Article I, Section 17, "Conjectures C and L"

* `ConstantEquation D f`: `f ∈ zK[[z]]` and `f = R + ∑_{d ∈ D} a_d V_d f` with constants `a_d ∈ K` and `R ∈ K(z)`,
  `R(0) = 0`, whose poles are roots of unity (so `R` is regular on the open disc).
* `mahler_form`: every `f ∈ 𝓕` satisfies such an equation with a finite set `D` of integers `d ≥ 2`.
* `mem_of_constantEquation`: conversely, every solution of such an equation lies in `𝓕`.
* `ConjectureLConstant`: the statement of Conjecture L of Article II for these equations.
* `conjectureL_iff_conjectureC`: an equivalence between two open statements, neither of them proved: Conjecture L for
  these equations is equivalent to Conjecture C (through Proposition 17.1).
No external input is used.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical

namespace CandidateI.Sections
noncomputable section

/-- An equation of Article II with constant weights and an input whose poles are roots of unity. -/
def ConstantEquation (D : Finset ℕ) (f : Series) : Prop :=
  PowerSeries.constantCoeff f = 0 ∧ ∃ (R : Series) (a : ℕ → K), AllowedRHS R ∧
    f = R + ∑ d ∈ D, a d • V d f

theorem index_zero (S : Alphabet) : index S 0 = 1 := by simp [index]

/-- **Section 17**: every `f ∈ 𝓕` satisfies `f = R + ∑_{d ∈ D} a_d V_d f` with constants `a_d ∈ K`, a finite set `D` of
integers `d ≥ 2` and `R ∈ K(z)` regular on the open disc with `R(0) = 0`; the poles of `R` are roots of unity.
Uses: none. Difference: none. -/
theorem mahler_form {f : Series} (hf : ∃ S, SolutionOn S f) :
    ∃ D : Finset ℕ, (∀ d ∈ D, 2 ≤ d) ∧ ConstantEquation D f := by
  obtain ⟨S, hs, z, P, hP, allowed⟩ := hf
  obtain ⟨T, L, sub, ht, A, -, -, crit⟩ := I4Base.PrimitiveSeeds.scalarAfterEnlargement hs hP allowed
  obtain ⟨B, hB, eq⟩ := (crit f).1 ⟨z, rfl⟩
  obtain ⟨Δ, N, one, hN⟩ := I4Base.Operators.commonVector (fun _ : Unit => B) fun _ j => (hB j).1
  have key : applyOp T Δ f = expression T L (N ()) := by
    rw [eq]
    exact I4Base.Operators.action_clear ht B Δ (N ()) (hN ())
  have c0 : Δ.coeff 0 = 1 := one
  have mem : (0 : T →₀ ℕ) ∈ Δ.support := by
    rw [mem_support_iff, c0]
    exact one_ne_zero
  have inj := indexInj ht
  let E := Δ.support.erase 0
  let a : ℕ → K := fun d => -Δ.coeff (Function.invFun (index T) d)
  have ha (e : T →₀ ℕ) : a (index T e) = -Δ.coeff e := by
    change -Δ.coeff (Function.invFun (index T) (index T e)) = _
    rw [Function.leftInverse_invFun inj e]
  refine ⟨E.image (index T), ?_, z, expression T L (N ()), a, expressionAllowed ht _, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.1 hd
    have h1 := indexPos ht e
    have h2 : index T e ≠ 1 := fun h =>
      (mem_erase.1 he).1 (inj (h.trans (index_zero T).symm))
    omega
  · rw [sum_image fun x _ y _ h => inj h, ← key]
    have split : applyOp T Δ f = f + ∑ e ∈ E, Δ.coeff e • V (index T e) f := by
      change ∑ e ∈ Δ.support, Δ.coeff e • V (index T e) f = _
      rw [← add_sum_erase _ _ mem, c0, index_zero, Vone, one_smul]
    rw [split, add_assoc, ← sum_add_distrib, sum_eq_zero, add_zero]
    intro e _
    rw [ha, neg_smul, add_neg_cancel]

theorem exists_index {S : Alphabet} {d : ℕ} (hd : d ≠ 0) (sub : d.primeFactors ⊆ S) :
    ∃ e : S →₀ ℕ, index S e = d := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun p => d.factorization p, ?_⟩
  exact (CandidateI.Thin.Fam.prod_eq S hd sub).symm

theorem applyOp_monomial {S : Alphabet} (e : S →₀ ℕ) (c : K) (f : Series) :
    applyOp S (monomial e c) f = c • V (index S e) f := by
  by_cases hc : c = 0
  · subst hc
    simp [applyOp]
  · unfold applyOp
    rw [support_monomial, ite_eq_right hc, sum_singleton, coeff_monomial, ite_eq_left rfl]

/-- The solutions in `zK[[z]]` of the equations with constant weights and inputs whose poles are roots of unity lie
in `𝓕`. -/
theorem mem_of_constantEquation {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) {f : Series}
    (h : ConstantEquation D f) : ∃ S, SolutionOn S f := by
  obtain ⟨z, R, a, allowed, eq⟩ := h
  let S : Alphabet := D.biUnion Nat.primeFactors
  have hs : PrimeSet S := fun p hp => by
    obtain ⟨d, -, h⟩ := mem_biUnion.1 hp
    exact Nat.prime_of_mem_primeFactors h
  have ex (d : ℕ) : ∃ e : S →₀ ℕ, d ∈ D → index S e = d := by
    by_cases hd : d ∈ D
    · obtain ⟨e, he⟩ := exists_index (S := S) (d := d) (by have := hD d hd; omega)
        fun p hp => mem_biUnion.2 ⟨d, hd, hp⟩
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hd⟩
  choose e he using ex
  let P : MvPolynomial S K := monomial 0 1 - ∑ d ∈ D, monomial (e d) (a d)
  have lin : ∀ Q : MvPolynomial S K, applyOp S Q f = operatorSeries hs f (Q : RowRing S) :=
    fun Q => (operateRow_polynomial hs Q z).symm
  have act : applyOp S P f = R := by
    rw [lin, show ((P : MvPolynomial S K) : RowRing S) =
        ((monomial 0 1 : MvPolynomial S K) : RowRing S) -
          ∑ d ∈ D, ((monomial (e d) (a d) : MvPolynomial S K) : RowRing S) from by
      change (I4Base.Operators.rowInclusion S) P = (I4Base.Operators.rowInclusion S) (monomial 0 1) -
        ∑ d ∈ D, (I4Base.Operators.rowInclusion S) (monomial (e d) (a d))
      rw [map_sub, map_sum], map_sub, map_sum, ← lin, applyOp_monomial, index_zero, Vone, one_smul]
    rw [sum_congr rfl fun d hd => show operatorSeries hs f
        ((monomial (e d) (a d) : MvPolynomial S K) : RowRing S) = a d • V d f by
      rw [← lin, applyOp_monomial, he d hd]]
    exact sub_eq_of_eq_add eq
  refine ⟨S, hs, z, P, fun h0 => ?_, act ▸ allowed⟩
  have c : P.coeff 0 = 1 := by
    change (monomial 0 1 - ∑ d ∈ D, monomial (e d) (a d) : MvPolynomial S K).coeff 0 = 1
    rw [coeff_sub, coeff_sum, coeff_monomial, ite_eq_left rfl, sum_eq_zero, sub_zero]
    intro d hd
    rw [coeff_monomial, ite_eq_right]
    intro h
    have h1 := he d hd
    rw [h, index_zero] at h1
    have := hD d hd
    omega
  rw [h0] at c
  simp at c

/-- The statement of **Conjecture L** (Lifting after dilation) of Article II, an open statement, not proved, for
the equations with constant weights and inputs whose poles are roots of unity: `f_1, …, f_t` satisfy equations with
substitutions in one finite set `D` of integers `≥ 2`; every relation `P` among the `f_i(α)` is the specialization at `α` of a relation over `K(z)` among the `f_i` and
finitely many dilates `V_{n_j} f_{i_j}` (`CandidateI.EquivCL.IsLift`). -/
def ConjectureLConstant : Prop :=
  ∀ (D : Finset ℕ), (∀ d ∈ D, 2 ≤ d) → ∀ (I : Type) [Fintype I] (f : I → Series),
    (∀ i, ConstantEquation D (f i)) → ∀ α : K, α ≠ 0 → ‖embed α‖ < 1 →
    ∀ P : MvPolynomial I K,
      aeval (fun i => ∑' n, embed (PowerSeries.coeff n (f i)) * embed α ^ n) P = 0 →
      ∃ (s : ℕ) (n : Fin s → ℕ) (i : Fin s → I), (∀ j, 1 ≤ n j) ∧
        ∃ Q : MvPolynomial (I ⊕ Fin s) (RatFunc K),
          CandidateI.EquivCL.IsLift (Sum.elim f fun j => V (n j) (f (i j))) α Q (rename Sum.inl P)

theorem ConstantEquation.mono {D D' : Finset ℕ} (sub : D ⊆ D') {f : Series}
    (h : ConstantEquation D f) : ConstantEquation D' f := by
  obtain ⟨z, R, a, allowed, eq⟩ := h
  have e : ∑ d ∈ D, a d • V d f = ∑ d ∈ D', (if d ∈ D then a d else 0) • V d f :=
    calc ∑ d ∈ D, a d • V d f = ∑ d ∈ D, (if d ∈ D then a d else 0) • V d f :=
          sum_congr rfl fun d hd => by rw [ite_eq_left hd]
      _ = _ := sum_subset sub fun d _ hd => by rw [ite_eq_right hd, zero_smul]
  exact ⟨z, R, fun d => if d ∈ D then a d else 0, allowed, eq.trans (congrArg (R + ·) e)⟩

/-- An equivalence between two open statements; neither Conjecture L nor Conjecture C is proved.
**Section 17**: "For such equations Conjecture L of [II] is equivalent to Conjecture C."
Uses: none. Difference: none; Conjecture L is stated with its own quantifiers (one set `D` for the list), and the
regularity of the coefficients of `Q` at `α` as in Proposition 17.1. -/
theorem conjectureL_iff_conjectureC : ConjectureLConstant ↔ ConjectureC := by
  constructor
  · intro h I _ f hf α nz lt
    choose D hD hE using fun i => mahler_form (hf i)
    refine (CandidateI.EquivCL.proposition_17_1 f hf α nz lt).2.1.2 fun P rel => ?_
    exact h (univ.biUnion D) (fun d hd => by
      obtain ⟨i, -, hi⟩ := mem_biUnion.1 hd
      exact hD i d hi) I f (fun i => (hE i).mono (subset_biUnion_of_mem D (mem_univ i))) α nz lt P rel
  · intro h D hD I _ f hf α nz lt P rel
    have sol := fun i => mem_of_constantEquation hD (hf i)
    exact (CandidateI.EquivCL.proposition_17_1 f sol α nz lt).2.1.1 (h I f sol α nz lt) P rel

end
end CandidateI.Sections
