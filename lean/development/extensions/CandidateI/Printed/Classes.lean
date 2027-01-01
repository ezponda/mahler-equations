import ArticleOne.I4BaseOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Lemma 16.3 (`privfactors`) and the example after Theorem 14.1

* `privfactors`: if no irreducible factor of a reduced denominator in one group divides a reduced
  denominator in another, the rank of the classes in `ℛ/A` is the sum of the ranks of the groups
  (`applications.tex`, lines 21 to 28).
* `coprime_independent`: fractions with nonconstant, pairwise coprime reduced denominators have
  independent classes.
* `inverse_class_ne_zero`: `(1 - ∑_i X_i)⁻¹` has nonzero class when `S ≠ ∅`
  (`sparse.tex`, line 47).

`ℛ` is the ring of fractions regular at the operator origin and `A = K[X_S]`; the classes are taken
in the quotient of all power series in `X_S` by `A`, which contains `ℛ/A`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base MvPolynomial
open scoped Classical

noncomputable section
namespace CandidateI.Printed

variable {S : Alphabet}

/-- The class `[B]` of a fraction modulo polynomials. -/
def fracClass (B : RowRing S) : RowRing S ⧸ Operators.polynomialRows S :=
  (Operators.polynomialRows S).mkQ B

theorem fracClass_zero {B : RowRing S} :
    fracClass B = 0 ↔ ∃ P : MvPolynomial S K, (P : RowRing S) = B := by
  rw [fracClass, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Operators.mem_polynomialRows]

theorem coe_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial S K) :
    ((∑ i ∈ s, P i : MvPolynomial S K) : RowRing S) = ∑ i ∈ s, (P i : RowRing S) := by
  change coeToMvPowerSeries.ringHom _ = _
  rw [map_sum]
  rfl

theorem coe_prod {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial S K) :
    ((∏ i ∈ s, P i : MvPolynomial S K) : RowRing S) = ∏ i ∈ s, (P i : RowRing S) := by
  change coeToMvPowerSeries.ringHom _ = _
  rw [map_prod]
  rfl

/-- If fractions with pairwise coprime denominators have a polynomial sum, each is a polynomial. -/
theorem split_groups {β : Type*} [Fintype β] (D M : β → MvPolynomial S K) (C : β → RowRing S)
    (nz : ∀ k, D k ≠ 0) (eq : ∀ k, (D k : RowRing S) * C k = M k)
    (coprime : ∀ k k', k ≠ k' → IsRelPrime (D k) (D k')) (P : MvPolynomial S K)
    (sum : ∑ k, C k = (P : RowRing S)) (k : β) : ∃ Q : MvPolynomial S K, (Q : RowRing S) = C k := by
  let E : MvPolynomial S K := ∏ j ∈ Finset.univ.erase k, D j
  have rel : IsRelPrime (D k) E := IsRelPrime.prod_right fun j hj =>
    coprime k j (Finset.ne_of_mem_erase hj).symm
  -- the other terms, multiplied by `E`, are polynomials
  have other : ∀ j ∈ Finset.univ.erase k,
      (E : RowRing S) * C j = ((∏ i ∈ (Finset.univ.erase k).erase j, D i) * M j :
        MvPolynomial S K) := by
    intro j hj
    rw [MvPolynomial.coe_mul, ← eq j, ← mul_assoc, ← MvPolynomial.coe_mul,
      Finset.prod_erase_mul _ _ hj]
  let R : MvPolynomial S K :=
    ∑ j ∈ Finset.univ.erase k, (∏ i ∈ (Finset.univ.erase k).erase j, D i) * M j
  have main : (E : RowRing S) * C k = ((E * P - R : MvPolynomial S K) : RowRing S) := by
    have h : C k = (P : RowRing S) - ∑ j ∈ Finset.univ.erase k, C j := by
      rw [← sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_right]
    have sub (A B : MvPolynomial S K) : ((A - B : MvPolynomial S K) : RowRing S) = A - B :=
      map_sub coeToMvPowerSeries.ringHom A B
    rw [h, mul_sub, sub, MvPolynomial.coe_mul, coe_sum, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl other)
  have poly : E * M k = D k * (E * P - R) := by
    apply MvPolynomial.coe_injective _ _
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← main, ← eq k]
    ring
  obtain ⟨Q, hQ⟩ := rel.dvd_of_dvd_mul_left ⟨_, poly⟩
  refine ⟨Q, ?_⟩
  have nz' : (D k : RowRing S) ≠ 0 := fun e => nz k
    (MvPolynomial.coe_injective _ _ (e.trans MvPolynomial.coe_zero.symm))
  apply mul_left_cancel₀ nz'
  rw [eq k, hQ, MvPolynomial.coe_mul]

/-- Dimensions add for subspaces without a nontrivial relation. -/
theorem finrank_iSup {V β : Type} [AddCommGroup V] [Module K V] [Fintype β] (W : β → Submodule K V)
    (fin : ∀ k, FiniteDimensional K (W k))
    (ind : ∀ w : ∀ k, W k, ∑ k, (w k).val = 0 → ∀ k, (w k).val = 0) :
    Module.finrank K (⨆ k, W k : Submodule K V) = ∑ k, Module.finrank K (W k) := by
  let T : (∀ k, W k) →ₗ[K] V := ∑ k, (W k).subtype ∘ₗ LinearMap.proj k
  have value (w : ∀ k, W k) : T w = ∑ k, (w k).val := by
    simp [T, LinearMap.sum_apply]
  have inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [value] at hw
    exact funext fun k => Subtype.ext (ind w hw k)
  have range : LinearMap.range T = ⨆ k, W k := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      rw [value]
      exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k (w k).property
    · refine iSup_le fun k v hv => ⟨Pi.single k ⟨v, hv⟩, ?_⟩
      rw [value, Finset.sum_eq_single k]
      · rw [Pi.single_eq_same]
      · intro k' _ hk
        rw [Pi.single_eq_of_ne hk]
        rfl
      · exact fun h => absurd (Finset.mem_univ _) h
  rw [← range, LinearMap.finrank_range_of_inj inj, Module.finrank_pi_fintype]

/-- **Lemma 16.3 (`privfactors`), first part.** Let `B_1, …, B_t ∈ ℛ` have reduced denominators
`den i`. Partition the indices into groups such that no irreducible factor of a reduced denominator
in one group divides a reduced denominator in another. Then the rank of the classes `[B_i]` in `ℛ/A`
is the sum of the ranks of the groups. -/
theorem privfactors {I β : Type} [Fintype I] [Fintype β] (B : I → RowRing S)
    (den num : I → MvPolynomial S K) (unit : ∀ i, constantCoeff (den i) = 1)
    (eq : ∀ i, (den i : RowRing S) * B i = num i) (_reduced : ∀ i, IsRelPrime (den i) (num i))
    (group : I → β)
    (separate : ∀ i i', group i ≠ group i' →
      ∀ ϖ, Irreducible ϖ → ϖ ∣ den i → ¬ ϖ ∣ den i') :
    Module.finrank K (Submodule.span K (Set.range fun i => fracClass (B i))) =
      ∑ k, Module.finrank K
        (Submodule.span K ((fun i => fracClass (B i)) '' {i | group i = k})) := by
  have nz : ∀ i, den i ≠ 0 := fun i e => by simpa [e] using unit i
  let D : β → MvPolynomial S K := fun k => ∏ i ∈ Finset.univ.filter (group · = k), den i
  have Dnz : ∀ k, D k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr fun i _ => nz i
  have coprime : ∀ k k', k ≠ k' → IsRelPrime (D k) (D k') := by
    intro k k' ne
    refine IsRelPrime.prod_left fun i hi => IsRelPrime.prod_right fun i' hi' => ?_
    have ne' : group i ≠ group i' := by
      rw [(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hi').2]
      exact ne
    exact WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => nz i h.1)
      fun ϖ irr h => separate i i' ne' ϖ irr h
  let W : β → Submodule K (RowRing S ⧸ Operators.polynomialRows S) := fun k =>
    Submodule.span K ((fun i => fracClass (B i)) '' {i | group i = k})
  have repr (k : β) (w : W k) : ∃ c : I → K,
      ∑ i ∈ Finset.univ.filter (group · = k), c i • fracClass (B i) = w.val := by
    have h := w.property
    have e : {i | group i = k} = ((Finset.univ.filter (group · = k) : Finset I) : Set I) := by
      ext i
      simp
    change w.val ∈ Submodule.span K ((fun i => fracClass (B i)) '' {i | group i = k}) at h
    rw [e] at h
    exact (Submodule.mem_span_image_finset_iff_exists_fun' K).mp h
  have ind (w : ∀ k, W k) (hw : ∑ k, (w k).val = 0) : ∀ k, (w k).val = 0 := by
    choose c hc using fun k => repr k (w k)
    let C : β → RowRing S := fun k => ∑ i ∈ Finset.univ.filter (group · = k), c k i • B i
    have cls (k : β) : fracClass (C k) = (w k).val := by
      rw [← hc k]
      simp only [C, fracClass, map_sum, map_smul]
    have total : fracClass (∑ k, C k) = 0 := by
      rw [← hw]
      simp only [← cls, fracClass, map_sum]
    obtain ⟨P, hP⟩ := fracClass_zero.mp total
    have clear (k : β) : (D k : RowRing S) * C k =
        ((∑ i ∈ Finset.univ.filter (group · = k),
          c k i • ((∏ j ∈ (Finset.univ.filter (group · = k)).erase i, den j) * num i) :
          MvPolynomial S K) : RowRing S) := by
      rw [coe_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [MvPolynomial.coe_smul, MvPolynomial.coe_mul, ← eq i, ← mul_assoc, ← MvPolynomial.coe_mul,
        Finset.prod_erase_mul _ _ hi, mul_smul_comm]
    intro k
    rw [← cls k]
    exact fracClass_zero.mpr (split_groups D _ C Dnz clear coprime P hP.symm k)
  have total : Submodule.span K (Set.range fun i => fracClass (B i)) = ⨆ k, W k := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem (group i) (Submodule.subset_span ⟨i, rfl, rfl⟩)
    · exact iSup_le fun k => Submodule.span_mono (Set.image_subset_range _ _)
  rw [total]
  exact finrank_iSup W (fun k => FiniteDimensional.span_of_finite K (Set.toFinite _)) ind

/-- **Lemma 16.3 (`privfactors`), second part**: fractions with nonconstant, pairwise coprime reduced
denominators have independent classes. -/
theorem coprime_independent {I : Type} [Fintype I] (B : I → RowRing S)
    (den num : I → MvPolynomial S K) (unit : ∀ i, constantCoeff (den i) = 1)
    (eq : ∀ i, (den i : RowRing S) * B i = num i) (reduced : ∀ i, IsRelPrime (den i) (num i))
    (nonconstant : ∀ i c, den i ≠ C c) (coprime : ∀ i i', i ≠ i' → IsRelPrime (den i) (den i')) :
    LinearIndependent K fun i => fracClass (B i) := by
  have nz : ∀ i, den i ≠ 0 := fun i e => by simpa [e] using unit i
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have total : fracClass (∑ i, c i • B i) = 0 := by
    rw [← hc]
    simp only [fracClass, map_sum, map_smul]
  obtain ⟨P, hP⟩ := fracClass_zero.mp total
  obtain ⟨Q, hQ⟩ := split_groups den (fun i => c i • num i) (fun i => c i • B i) nz
    (fun i => by rw [mul_smul_comm, eq i, MvPolynomial.coe_smul]) coprime P hP.symm i
  by_contra ci
  have dvd : den i ∣ num i := by
    refine ⟨(c i)⁻¹ • Q, MvPolynomial.coe_injective _ _ ?_⟩
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_smul, hQ, smul_smul, inv_mul_cancel₀ ci, one_smul,
      eq i]
  have u : IsUnit (den i) := reduced i dvd_rfl dvd
  exact nonconstant i _ (totalDegree_eq_zero_iff_eq_C.mp
    (isUnit_iff_totalDegree_of_isReduced.mp u).2)

/-- **After Theorem 14.1**: `B = (1 - ∑_i X_i)⁻¹` has nonzero class when `S ≠ ∅`. -/
theorem inverse_class_ne_zero (nonempty : S.Nonempty) (B : RowRing S)
    (hB : ((1 - ∑ i, X i : MvPolynomial S K) : RowRing S) * B = 1) : fracClass B ≠ 0 := by
  intro h
  obtain ⟨P, rfl⟩ := fracClass_zero.mp h
  have eq : (1 - ∑ i, X i : MvPolynomial S K) * P = 1 := by
    apply MvPolynomial.coe_injective _ _
    rw [MvPolynomial.coe_mul, hB, MvPolynomial.coe_one]
  obtain ⟨p, hp⟩ := nonempty
  have := congrArg (eval (Pi.single (⟨p, hp⟩ : S) (1 : K))) eq
  rw [map_mul, map_sub, map_one, map_sum] at this
  simp at this

/-- The same class, for the vector whose only entry is on the seed `Θ`. -/
theorem inverse_symbolClass_ne_zero (nonempty : S.Nonempty) (B : RowRing S)
    (hB : ((1 - ∑ i, X i : MvPolynomial S K) : RowRing S) * B = 1) (Θ : Option Label) :
    Operators.symbolClass (fun _ : ({Θ} : Labels) => B) ≠ 0 := fun h =>
  inverse_class_ne_zero nonempty B hB (congrFun h ⟨Θ, Finset.mem_singleton_self Θ⟩)

end CandidateI.Printed
