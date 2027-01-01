import Core.Return172
noncomputable section
namespace II174.Orbit
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Classical
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]

abbrev chart (C : Type) [Field C] {Ω : Type} [Field Ω] [Algebra C Ω] (x : Ω) :=
  Algebra.adjoin C ({x} : Set Ω)
def mini (F : IntermediateField C Ω) (y : Ω) :=
  (minpoly F y).map (algebraMap F Ω)

variable {x y : Ω}
theorem chartCoeff (hx : Transcendental C x) (h : IsIntegral (chart C x) y) (i : ℕ) :
    (mini C⟮x⟯ y).coeff i ∈ chart C x := by
  let : IsIntegrallyClosed (chart C x) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental C x hx).toRingEquiv
  unfold mini
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' C⟮x⟯ h,coeff_map,coeff_map]
  exact ((minpoly (chart C x) y).coeff i).property

theorem invField (C : Type) [Field C] [Algebra C Ω] (x : Ω) : C⟮x⁻¹⟯ = C⟮x⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (inv_mem (mem_adjoin_simple_self C x))
  · apply adjoin_simple_le_iff.mpr
    simpa using inv_mem (mem_adjoin_simple_self C x⁻¹)

theorem scale (F : IntermediateField C Ω) (a : Ω) (ha : a ∈ F) (hn : a ≠ 0)
    (hy : IsIntegral F y) (i : ℕ) :
    (mini F (a*y)).coeff i = (mini F y).coeff i * a^((mini F y).natDegree-i) := by
  let u : F := ⟨a,ha⟩
  have un : u ≠ 0 := fun h => hn (congrArg Subtype.val h)
  change ((minpoly F (u • y)).map (algebraMap F Ω)).coeff i = _
  rw [IsIntegrallyClosed.minpoly_smul un hy,coeff_map,coeff_scaleRoots,map_mul,map_pow]
  simp only [mini,coeff_map,natDegree_map]
  rfl

theorem rev (xn : x ≠ 0) (P : C[X]) :
    aeval x⁻¹ P.reverse * x^P.natDegree = aeval x P := by
  let : Invertible x := invertibleOfNonzero xn
  simpa only [invOf_eq_inv,aeval_def] using eval₂_reverse_mul_pow (algebraMap C Ω) x P

theorem bound {D : ℕ} (hx : Transcendental C x) (P : C[X])
    (h : x⁻¹^D * aeval x P ∈ chart C x⁻¹) : P.natDegree ≤ D := by
  by_cases z : P = 0
  · simp [z]
  have xn := hx.ne_zero
  rw [chart,Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨R,e⟩ := h
  change aeval x⁻¹ R = _ at e
  have E : P*X^R.natDegree = R.reverse*X^D := by
    apply transcendental_iff_injective.mp hx
    rw [map_mul,map_mul,map_pow,map_pow,aeval_X]
    have r := rev (inv_ne_zero xn) R
    rw [inv_inv,e,inv_pow,inv_pow] at r
    field_simp at r
    rw [mul_comm];exact r.symm
  have H := congrArg natDegree E
  rw [natDegree_mul z (pow_ne_zero _ X_ne_zero),natDegree_X_pow] at H
  have R' := natDegree_mul_le (p:=R.reverse) (q:=(X : C[X])^D)
  rw [natDegree_X_pow] at R'
  have := reverse_natDegree_le R
  omega

def Bounded (C : Type) [Field C] {Ω : Type} [Field Ω] [Algebra C Ω] (x : Ω) (D : ℕ) (y : Ω) :=
  IsIntegral (chart C x) y ∧ IsIntegral (chart C x⁻¹) (x⁻¹^D*y)

theorem boundedCoeff {D : ℕ} (hx : Transcendental C x) (h : Bounded C x D y)
    (hy : IsIntegral C⟮x⟯ y) (i : ℕ) :
    ∃ P : C[X], aeval x P = (mini C⟮x⟯ y).coeff i ∧
      P.natDegree ≤ D*((mini C⟮x⟯ y).natDegree-i) := by
  have m := chartCoeff hx h.1 i
  rw [chart,Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P,e⟩ := m
  refine ⟨P,e,bound hx P ?_⟩
  have tx : Transcendental C x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  have r := chartCoeff tx h.2 i
  rw [invField,scale _ _ (pow_mem (inv_mem (mem_adjoin_simple_self C x)) D)
    (pow_ne_zero _ (inv_ne_zero hx.ne_zero)) hy,← pow_mul,mul_comm] at r
  change aeval x P = _ at e
  rwa [e]

theorem mirror (hx : x ≠ 0) (u : chart C x) :
    ∃ n : ℕ, (u : Ω)*x⁻¹^n ∈ chart C x⁻¹ := by
  obtain ⟨P,e⟩ : ∃ P : C[X], aeval x P = u.val := by
    have aux (z : Ω) (h : z ∈ chart C x) : ∃ P : C[X], aeval x P = z := by
      rw [chart,Algebra.adjoin_singleton_eq_range_aeval] at h
      exact h
    exact aux _ u.property
  refine ⟨P.natDegree,?_⟩
  rw [chart,Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨P.reverse,?_⟩
  rw [inv_pow]
  exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hx)).mpr ((rev hx P).trans e)

theorem clear (hx : Transcendental C x) (h : IsAlgebraic C⟮x⟯ y) :
    ∃ (a : Ω) (D : ℕ), a ∈ C⟮x⟯ ∧ a ≠ 0 ∧ Bounded C x D (a*y) := by
  obtain ⟨u,un,hu⟩ := (h.restrictScalars (chart C x)).exists_integral_multiple
  have h' : IsAlgebraic C⟮x⁻¹⟯ y := by rwa [invField]
  obtain ⟨v,vn,hv⟩ := (h'.restrictScalars (chart C x⁻¹)).exists_integral_multiple
  obtain ⟨m,hm⟩ := mirror hx.ne_zero u
  obtain ⟨n,hn⟩ := mirror (inv_ne_zero hx.ne_zero) v
  rw [inv_inv] at hn
  let U : chart C x := ⟨_,hn⟩
  let V : chart C x⁻¹ := ⟨_,hm⟩
  refine ⟨U.val*u.val,n+m,algebra_adjoin_le_adjoin C {x} (mul_mem U.property u.property),?_,?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (fun e => vn (Subtype.ext e)) (pow_ne_zero _ hx.ne_zero))
      (fun e => un (Subtype.ext e))
  · rw [mul_assoc];exact hu.smul U
  · have H := hv.smul V
    change IsIntegral _ (u.val*x⁻¹^m * (v.val*y)) at H
    change IsIntegral _ (x⁻¹^(n+m)*(v.val*x^n*u.val*y))
    convert H using 1
    rw [pow_add,inv_pow,inv_pow]
    field_simp [hx.ne_zero]
