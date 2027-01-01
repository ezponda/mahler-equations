import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace I4Base.Descent
open NumberField Finset MvPolynomial
open scoped NumberField Classical
abbrev Alg := ↥(algebraicClosure ℚ ℂ)
abbrev emb : Alg →+* ℂ := algebraMap Alg ℂ
abbrev inc (L : IntermediateField ℚ Alg) : L →+* Alg := algebraMap L Alg
abbrev place (L : IntermediateField ℚ Alg) := emb.comp (inc L)

variable {J : Type}

theorem finiteField (s : Finset Alg) :
    ∃ L : IntermediateField ℚ Alg, FiniteDimensional ℚ L ∧ ∀ x ∈ s, x ∈ L := by
  refine ⟨IntermediateField.adjoin ℚ (s : Set Alg),?_,fun _ h =>
    IntermediateField.subset_adjoin ℚ (s : Set Alg) h⟩
  exact IntermediateField.finiteDimensional_adjoin fun x _ =>
    (isIntegral_algebraMap_iff (R:=ℚ)).mp (mem_algebraicClosure_iff.mp x.property).isIntegral

def coeffs (P : MvPolynomial J Alg) := P.support.image (fun i => P.coeff i)

theorem descend (L : IntermediateField ℚ Alg) (P : MvPolynomial J Alg)
    (h : ∀ x ∈ coeffs P, x ∈ L) :
    ∃ Q : MvPolynomial J L, MvPolynomial.map (inc L) Q = P := by
  let c (i : P.support) : L := ⟨P.coeff i, h _ (mem_image_of_mem _ i.property)⟩
  refine ⟨∑ i : P.support, monomial i.val (c i),?_⟩
  rw [map_sum]
  simp_rw [map_monomial]
  exact (Finset.sum_subtype P.support (fun _ => Iff.rfl)
    (fun t => monomial t (P.coeff t))).symm.trans P.as_sum.symm

theorem clear {F : Type} [Field F] [NumberField F] (P : MvPolynomial J F) :
    ∃ (b : 𝓞 F) (Q : MvPolynomial J (𝓞 F)), b ≠ 0 ∧
      MvPolynomial.map (algebraMap (𝓞 F) F) Q = C (b:F)*P := by
  obtain ⟨b,t⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 F))
    P.support (fun i => P.coeff i)
  choose c e using fun i : P.support => t i.val i.property
  refine ⟨b.val,∑ i : P.support, monomial i.val (c i),
    mem_nonZeroDivisors_iff_ne_zero.mp b.property,?_⟩
  rw [map_sum]
  conv_rhs => rhs; rw [P.as_sum]
  rw [mul_sum,sum_subtype P.support (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro i _
  rw [map_monomial,C_mul_monomial]
  exact congrArg (monomial i.val) ((e i).trans (Algebra.smul_def _ _))

theorem transport {F T : Type} [Field F] [Field T] (i : F →+* T) (j : T →+* ℂ)
    (y : J → ℂ) (P : MvPolynomial J F) :
    eval₂Hom j y (MvPolynomial.map i P) = eval₂Hom (j.comp i) y P :=
  eval₂_map i y j P

def IntegralFree (L : IntermediateField ℚ Alg) (y : J → ℂ) :=
  ∀ Q : MvPolynomial J (𝓞 L), Q ≠ 0 →
    eval₂Hom ((place L).comp (algebraMap (𝓞 L) L)) y Q ≠ 0

theorem fieldFree (L : IntermediateField ℚ Alg) [NumberField L] (y : J → ℂ)
    (h : IntegralFree L y) (P : MvPolynomial J L) (nz : P ≠ 0) :
    eval₂Hom (place L) y P ≠ 0 := by
  obtain ⟨b,Q,bn,e⟩ := clear P
  have b0 : (b:L) ≠ 0 := by
    intro z
    exact bn (Subtype.ext z)
  have q : Q ≠ 0 := by
    intro z
    rw [z,map_zero] at e
    exact (mul_ne_zero ((map_ne_zero_iff _ (C_injective J L)).mpr b0) nz) e.symm
  intro z
  apply h Q q
  change eval₂ ((place L).comp (algebraMap (𝓞 L) L)) y Q = 0
  rw [← eval₂_map,e,eval₂_mul]
  exact mul_eq_zero_of_right _ z

theorem overAlg (s : Finset Alg) (y : J → ℂ)
    (h : ∀ L : IntermediateField ℚ Alg, ∀ [NumberField L],
      (∀ x ∈ s, x ∈ L) → IntegralFree L y)
    (P : MvPolynomial J Alg) (nz : P ≠ 0) : eval₂Hom emb y P ≠ 0 := by
  obtain ⟨L,fin,t⟩ := finiteField (s ∪ coeffs P)
  letI : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨Q,e⟩ := descend L P (fun x hx => t x (mem_union_right _ hx))
  have b : Q ≠ 0 := by intro z; exact nz (by rw [← e,z,map_zero])
  rw [← e,transport]
  exact fieldFree L y (h L (fun x hx => t x (mem_union_left _ hx))) Q b
end I4Base.Descent
