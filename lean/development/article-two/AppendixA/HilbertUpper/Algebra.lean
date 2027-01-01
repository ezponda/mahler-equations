import AppendixA.HilbertUpper.Noether

/-!
# Algebraic tools for the generic sections (Lemma A.5, upper bound)

* `map_mem_productsLe`, `productsLe_le_span`: a `k`-algebra map into a `K`-algebra carries the
  degree filtration `k[z]_{≤n}` into `K[φ ∘ z]_{≤n}`, and `K[φ ∘ y]_{≤m}` is spanned by the image
  of `k[y]_{≤m}`.
* `indP_of_frac`: independence over a fraction field follows from independence over the ring.
* `extract`: coefficient extraction for the specialisation `a_i ↦ u_i` (`i ∈ D`), `a_i ↦ X_i`.
* `vandermonde_span`, `vandermonde_indP`: `d` distinct Vandermonde combinations of `τ` are a linear
  change of coordinates.
-/

universe u

namespace A173

open MvPolynomial OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

lemma totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] {τ : Type*}
    (f : R →+* S) (p : MvPolynomial τ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

section Transport

variable {k : Type u} [Field k] {K : Type*} [Field K] [Algebra k K]
  {R : Type*} [CommRing R] [Algebra k R] {R' : Type*} [CommRing R'] [Algebra K R'] [Algebra k R']
  [IsScalarTower k K R']

/-- A `k`-algebra map sends `k[z]_{≤n}` into `K[φ ∘ z]_{≤n}`. -/
lemma map_mem_productsLe {τ : Type*} (φ : R →ₐ[k] R') (z : τ → R) {n : ℕ} {x : R}
    (hx : x ∈ productsLe k z n) : φ x ∈ productsLe K (φ ∘ z) n := by
  rw [← map_restrict] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  have h1 : φ ((aeval z).toLinearMap p) = aeval (φ ∘ z) (map (algebraMap k K) p) := by
    rw [aeval_map_algebraMap, AlgHom.toLinearMap_apply, ← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h1]
  exact aeval_productsLe ((totalDegree_map_le' _ _).trans ((mem_restrictTotalDegree _ _ _).mp hp)) _

omit [Algebra k K] [IsScalarTower k K R'] in
/-- `K[φ ∘ y]_{≤m}` is the `K`-span of `φ(k[y]_{≤m})`. -/
lemma productsLe_le_span {σ : Type*} (φ : R →ₐ[k] R') (y : σ → R) (m : ℕ) :
    productsLe K (φ ∘ y) m ≤ Submodule.span K (φ '' productsLe k y m) := by
  rw [← map_restrict]
  rintro _ ⟨p, hp, rfl⟩
  rw [AlgHom.toLinearMap_apply, p.as_sum, map_sum]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have hdeg : (β.sum fun _ e => e) ≤ m :=
    (le_totalDegree hβ).trans ((mem_restrictTotalDegree _ _ _).mp hp)
  have hmem : aeval y (monomial β (1 : k)) ∈ productsLe k y m := by
    refine aeval_productsLe ?_ y
    rw [totalDegree_monomial _ one_ne_zero]
    exact hdeg
  have h1 : aeval (φ ∘ y) (monomial β (p.coeff β)) =
      p.coeff β • φ (aeval y (monomial β (1 : k))) := by
    simp only [aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod, map_pow,
      Function.comp_apply, Algebra.smul_def]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hmem, rfl⟩)

end Transport

section Frac

variable {A : Type*} [CommRing A] [IsDomain A] {K : Type*} [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- Clearing denominators in finitely many polynomials. -/
lemma clear {τ ι : Type*} (S : Finset ι) (p : ι → MvPolynomial τ K) :
    ∃ a : A, a ≠ 0 ∧ ∀ μ ∈ S, ∃ q : MvPolynomial τ A,
      map (algebraMap A K) q = C (algebraMap A K a) * p μ := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A)
    (S.biUnion fun μ => (p μ).coeffs)
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, fun μ hμ => ?_⟩
  have : C (algebraMap A K b) * p μ ∈ Set.range (map (algebraMap A K) : MvPolynomial τ A → _) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨β, hβ, rfl⟩ := mem_coeffs_iff.mp hx
    rw [coeff_C_mul]
    by_cases h0 : AddMonoidAlgebra.coeff (p μ) β = 0
    · rw [h0, mul_zero]; exact ⟨0, map_zero _⟩
    · have hc : AddMonoidAlgebra.coeff (p μ) β ∈ S.biUnion fun μ => (p μ).coeffs :=
        Finset.mem_biUnion.mpr ⟨μ, hμ, mem_coeffs_iff.mpr ⟨β, mem_support_iff.mpr h0, rfl⟩⟩
      obtain ⟨r, hr⟩ := hb _ hc
      exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  obtain ⟨q, hq⟩ := this
  exact ⟨q, hq⟩

lemma C_algebraMap_ne_zero {τ : Type*} {a : A} (ha : a ≠ 0) :
    C (algebraMap A K a) ≠ (0 : MvPolynomial τ K) := by
  rw [Ne, C_eq_zero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha)

variable {R : Type*} [CommRing R] [Algebra K R]

/-- Independence over `Frac A` from independence over `A`. -/
lemma indP_of_frac {τ ι : Type*} (z : τ → R) (S : Finset ι) (b : ι → R)
    (h : ∀ q : ι → MvPolynomial τ A,
      ∑ μ ∈ S, aeval z (map (algebraMap A K) (q μ)) * b μ = 0 → ∀ μ ∈ S, q μ = 0) :
    IndP (F := K) z S b := by
  classical
  intro p hp
  obtain ⟨a, ha, hq⟩ := clear (A := A) S p
  choose! q hq using hq
  have h0 := h q (by
    rw [Finset.sum_congr rfl fun μ hμ => by rw [hq μ hμ]]
    simp only [map_mul, aeval_C, mul_assoc, ← Finset.mul_sum, hp, mul_zero])
  intro μ hμ
  have := hq μ hμ
  rw [h0 μ hμ, map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left (C_algebraMap_ne_zero ha)

end Frac

section Extract

variable {k : Type u} [Field k] {B : Type*} [CommRing B] [Algebra k B]
  {N : Type*} [DecidableEq N]

/-- `a_i ↦ u_i` for `i ∈ D`, `a_i ↦ X_i` otherwise. -/
noncomputable def kap0 (D : Finset N) (u : N → B) : MvPolynomial N k →ₐ[k] MvPolynomial N B :=
  aeval fun i => if i ∈ D then C (u i) else X i

/-- Splitting `τ ⊕ N` into the free variables `N ∖ D` and the constants `τ ⊕ D`. -/
def splitVar (D : Finset N) {τ : Type*} : τ ⊕ N → {i // i ∉ D} ⊕ (τ ⊕ {i // i ∈ D}) :=
  Sum.elim (fun j => Sum.inr (Sum.inl j))
    fun i => if h : i ∈ D then Sum.inr (Sum.inr ⟨i, h⟩) else Sum.inl ⟨i, h⟩

lemma splitVar_injective (D : Finset N) {τ : Type*} :
    Function.Injective (splitVar D (τ := τ)) := by
  let ρ : {i // i ∉ D} ⊕ (τ ⊕ {i // i ∈ D}) → τ ⊕ N :=
    Sum.elim (fun i => Sum.inr i.1) (Sum.elim Sum.inl fun i => Sum.inr i.1)
  refine Function.LeftInverse.injective (g := ρ) ?_
  rintro (j | i)
  · rfl
  · by_cases h : i ∈ D
    · simp only [splitVar, Sum.elim_inr, h, dite_true]; rfl
    · simp only [splitVar, Sum.elim_inr, h, dite_false]; rfl

lemma extract_factor (D : Finset N) (u : N → B) {τ : Type*} (w : τ → B)
    (Q : MvPolynomial (τ ⊕ N) k) :
    eval₂ (kap0 (k := k) D u).toRingHom (fun j => C (w j)) (sumAlgEquiv k τ N Q) =
      rename Subtype.val (map (aeval (R := k) (Sum.elim w fun i : {i // i ∈ D} => u i)).toRingHom
        (sumAlgEquiv k {i // i ∉ D} (τ ⊕ {i // i ∈ D}) (rename (splitVar D) Q))) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [sumAlgEquiv_C_inl, eval₂_C, rename_C, map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, kap0, aeval_C, MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, eval₂_mul, hp]
    congr 1
    rcases v with j | i
    · simp [splitVar]
    · by_cases h : i ∈ D
      · simp [splitVar, kap0, h]
      · simp [splitVar, kap0, h]

omit [DecidableEq N] in
lemma extract_aux (D : Finset N) (u : N → B) {τ ι : Type*} (w : τ → B) (S : Finset ι)
    (b : ι → B) (hind : IndP (F := k) (Sum.elim w fun i : {i // i ∈ D} => u i) S b)
    (G : ι → MvPolynomial {i // i ∉ D} (MvPolynomial (τ ⊕ {i // i ∈ D}) k))
    (hT : ∑ μ ∈ S, rename Subtype.val
      (map (aeval (R := k) (Sum.elim w fun i : {i // i ∈ D} => u i)).toRingHom (G μ)) *
        C (b μ) = 0) :
    ∀ μ ∈ S, G μ = 0 := by
  have hT' : ∑ μ ∈ S, map (aeval (R := k) (Sum.elim w fun i : {i // i ∈ D} => u i)).toRingHom
      (G μ) * C (b μ) = 0 := by
    apply rename_injective (R := B) _ Subtype.val_injective
    rw [map_zero, ← hT, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [map_mul, rename_C]
  have hcoeff : ∀ γ, ∀ μ ∈ S, AddMonoidAlgebra.coeff (G μ) γ = 0 := by
    intro γ
    apply hind (fun μ => AddMonoidAlgebra.coeff (G μ) γ)
    have := congrArg (fun p => AddMonoidAlgebra.coeff p γ) hT'
    have hz : AddMonoidAlgebra.coeff (0 : MvPolynomial {i // i ∉ D} B) γ = 0 := by simp
    simp only [coeff_sum, hz] at this
    rw [← this]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [mul_comm _ (C (b μ)), coeff_C_mul, coeff_map, mul_comm]
    rfl
  intro μ hμ
  ext γ
  rw [hcoeff γ μ hμ]
  simp

/-- Coefficient extraction: if the `b_μ` are independent over `k[w, u_D]`, then they stay
independent after `a_i ↦ u_i` (`i ∈ D`), `a_i ↦ X_i` (`i ∉ D`), `Y_j ↦ w_j`. -/
lemma extract (D : Finset N) (u : N → B) {τ ι : Type*} (w : τ → B) (S : Finset ι) (b : ι → B)
    (hind : IndP (F := k) (Sum.elim w fun i : {i // i ∈ D} => u i) S b)
    (q : ι → MvPolynomial τ (MvPolynomial N k))
    (hq : ∑ μ ∈ S, eval₂ (kap0 (k := k) D u).toRingHom (fun j => C (w j)) (q μ) * C (b μ) = 0) :
    ∀ μ ∈ S, q μ = 0 := by
  have hG := extract_aux D u w S b hind
    (fun μ => sumAlgEquiv k {i // i ∉ D} (τ ⊕ {i // i ∈ D})
      (rename (splitVar D) ((sumAlgEquiv k τ N).symm (q μ)))) (by
    rw [← hq]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← extract_factor, AlgEquiv.apply_symm_apply])
  intro μ hμ
  have h1 := hG μ hμ
  rw [AddEquivClass.map_eq_zero_iff] at h1
  have h2 : (sumAlgEquiv k τ N).symm (q μ) = 0 :=
    rename_injective _ (splitVar_injective D) (by rw [h1, map_zero])
  rw [← (sumAlgEquiv k τ N).apply_symm_apply (q μ), h2, map_zero]

end Extract

section Vandermonde

variable {k : Type u} [Field k] {B : Type*} [CommRing B] [Algebra k B] {d : ℕ}

/-- `ū_i = Σ_l λ_i^l τ_l`. -/
noncomputable def ubar (τ : Fin d → B) (lam : ℕ → k) (i : ℕ) : B :=
  ∑ l : Fin d, lam i ^ (l : ℕ) • τ l

variable (τ : Fin d → B) {lam : ℕ → k} (hlam : Function.Injective lam)
  {W : Type*} [Fintype W] (hW : Fintype.card W = d) {ν : W → ℕ} (hν : Function.Injective ν)
include hlam hW hν

lemma vandermonde_span (l : Fin d) :
    τ l ∈ Submodule.span k (Set.range (ubar τ lam ∘ ν)) := by
  classical
  set e := Fintype.equivFinOfCardEq hW
  set V := Matrix.vandermonde fun j => lam (ν (e.symm j))
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (hlam.comp (hν.comp e.symm.injective)))
  have key : ∑ j, V⁻¹ l j • ubar τ lam (ν (e.symm j)) = τ l := by
    simp only [ubar, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    have : ∀ l' : Fin d, ∑ j, V⁻¹ l j * lam (ν (e.symm j)) ^ (l' : ℕ) = (V⁻¹ * V) l l' :=
      fun l' => by
      rw [Matrix.mul_apply]
      rfl
    simp_rw [this, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply, ite_smul, one_smul,
      zero_smul]
    simp
  rw [← key]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.symm j, rfl⟩)

lemma vandermonde_indP {ι : Type*} {S : Finset ι} {b : ι → B} (h : IndP (F := k) τ S b) :
    IndP (F := k) (ubar τ lam ∘ ν) S b := by
  classical
  set e := Fintype.equivFinOfCardEq hW
  set V := Matrix.vandermonde fun j => lam (ν (e.symm j))
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr
    (Matrix.det_vandermonde_ne_zero_iff.mpr (hlam.comp (hν.comp e.symm.injective)))
  set ℓ : W → MvPolynomial (Fin d) k := fun v => ∑ l : Fin d, C (lam (ν v) ^ (l : ℕ)) * X l with hℓdef
  set ℓ' : Fin d → MvPolynomial W k := fun l => ∑ j, C (V⁻¹ l j) * X (e.symm j) with hℓ'def
  have hℓ : ∀ v, aeval τ (ℓ v) = ubar τ lam (ν v) := by
    intro v
    simp only [hℓdef, ubar, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
  have hinv : (aeval ℓ').comp (aeval ℓ) = AlgHom.id k (MvPolynomial W k) := by
    apply algHom_ext
    intro v
    rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    have h1 : aeval ℓ' (ℓ v) =
        ∑ j, C (∑ l : Fin d, lam (ν v) ^ (l : ℕ) * V⁻¹ l j) * X (e.symm j) := by
      simp only [hℓdef, hℓ'def, map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc]
    have h2 : ∀ j, ∑ l : Fin d, lam (ν v) ^ (l : ℕ) * V⁻¹ l j = (V * V⁻¹) (e v) j := fun j => by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [V, Matrix.vandermonde_apply]
    rw [h1]
    simp_rw [h2, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply]
    simp
  have hcomp : ∀ r : MvPolynomial W k, aeval (ubar τ lam ∘ ν) r = aeval τ (aeval ℓ r) := by
    intro r
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext v
    exact (hℓ v).symm
  intro p hp μ hμ
  have h0 := h (fun μ => aeval ℓ (p μ)) (by simpa only [hcomp] using hp)
  have := congrArg (fun f => f (p μ)) hinv
  simp only [AlgHom.comp_apply, AlgHom.id_apply, h0 μ hμ, map_zero] at this
  exact this.symm

end Vandermonde

section Empty

variable {k : Type u} [Field k] {B : Type*} [CommRing B] [Algebra k B]

/-- With no variables, `IndP` is linear independence. -/
lemma indP_of_isEmpty {W ι : Type*} [IsEmpty W] (z : W → B) {S : Finset ι} {b : ι → B}
    (h : ∀ c : ι → k, ∑ μ ∈ S, c μ • b μ = 0 → ∀ μ ∈ S, c μ = 0) : IndP (F := k) z S b := by
  intro p hp μ hμ
  have h0 := h (fun μ => AddMonoidAlgebra.coeff (p μ) 0) (by
    rw [← hp]
    refine Finset.sum_congr rfl fun ν _ => ?_
    conv_rhs => rw [eq_C_of_isEmpty (p ν)]
    rw [aeval_C, Algebra.smul_def])
  rw [eq_C_of_isEmpty (p μ), h0 μ hμ, map_zero]

end Empty

end A173
