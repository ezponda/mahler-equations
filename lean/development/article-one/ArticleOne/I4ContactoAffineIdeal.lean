import ArticleOne.I4ContactoAffineBasis
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto.AffineClassBasis
noncomputable section

variable {I F : Type} [Fintype I] [NormedField F] [CompleteSpace F]
variable {f : I → Series} {α : K} {B : Finset I} (A : AffineClassBasis f α B)

def row (i : I) : MvPolynomial (↥B) K :=
  C (A.offset i) + ∑ j : ↥B, C (A.coordinate i j)*X j

def substitute : MvPolynomial I K →ₐ[K] MvPolynomial (↥B) K := aeval A.row

theorem generator (i : I) :
    X i - rename (fun j : ↥B => j.val) (A.row i) ∈ Ideal.span (generators f α) := by
  refine Ideal.subset_span ⟨ArticleI.residual i (fun j : ↥B => j.val) (A.coordinate i),
    A.offset i,A.regular i,?_⟩
  have e := ArticleI.residualSum (fun j => (X j : MvPolynomial I K)) i
    (fun j : ↥B => j.val) (A.coordinate i)
  simp only [Algebra.smul_def,algebraMap_eq] at e
  simp only [ArticleI.affine,e,row,map_add,map_sum,map_mul,rename_C,rename_X]
  ring

theorem difference (P : MvPolynomial I K) :
    P - rename (fun j : ↥B => j.val) (A.substitute P) ∈ Ideal.span (generators f α) := by
  let Q := Ideal.Quotient.mkₐ K (Ideal.span (generators f α))
  have g : Q = (Q.comp (rename (fun j : ↥B => j.val))).comp A.substitute := by
    apply algHom_ext
    intro i
    simp only [substitute,AlgHom.comp_apply,aeval_X]
    exact Ideal.Quotient.eq.mpr (A.generator i)
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun g P)

theorem substitute_ne_zero {P : MvPolynomial I K} (h : P ∉ Ideal.span (generators f α)) :
    A.substitute P ≠ 0 := by
  intro z
  exact h (by simpa only [z,map_zero,sub_zero] using A.difference P)

theorem evaluatedRow (φ : K →+* F) (y : I → F)
    (value : ∀ i, HasSum (I4Descenso.Specialization.term φ (f i) (φ α)) (y i))
    (absolute : ∀ i, Summable (fun n => ‖placeTerm φ (φ α) (f i) n‖)) (i : I) :
    eval₂Hom φ (fun j : ↥B => y j.val) (A.row i) = y i := by
  let : Algebra K F := φ.toAlgebra
  have e := I4Descenso.Specialization.regularSum φ (A.regular i)
    (I4Descenso.Specialization.linearSum φ value _)
    (absoluteLinearValue φ absolute _)
  have he := ArticleI.residualSum y i (fun j : ↥B => j.val) (A.coordinate i)
  change (∑ j, φ (ArticleI.residual i _ (A.coordinate i) j)*y j) =
    y i - ∑ j : ↥B, φ (A.coordinate i j)*y j.val at he
  rw [he] at e
  change aeval (fun j : ↥B => y j.val) (A.row i) = _
  simp only [row,map_add,map_sum,map_mul,aeval_C,aeval_X]
  change φ (A.offset i)+(∑ j : ↥B, φ (A.coordinate i j)*y j.val) = y i
  linear_combination -e

theorem evaluatedSubstitute (φ : K →+* F) (y : I → F)
    (value : ∀ i, HasSum (I4Descenso.Specialization.term φ (f i) (φ α)) (y i))
    (absolute : ∀ i, Summable (fun n => ‖placeTerm φ (φ α) (f i) n‖))
    (P : MvPolynomial I K) :
    eval₂Hom φ (fun j : ↥B => y j.val) (A.substitute P) = eval₂Hom φ y P := by
  let : Algebra K F := φ.toAlgebra
  have e : (aeval (fun j : ↥B => y j.val)).comp A.substitute = (aeval y : MvPolynomial I K →ₐ[K] F) := by
    apply algHom_ext
    intro i
    simp only [substitute,AlgHom.comp_apply,aeval_X]
    exact A.evaluatedRow φ y value absolute i
  exact DFunLike.congr_fun e P

theorem generatorCoefficientZero {c : I → K} {k : K}
    (h : RegularValue (∑ i, c i • f i) α k) (j : ↥B) :
    ∑ i, c i*A.coordinate i j = 0 := by
  have rat : (∑ i, c i • f i) ∈ rational := by
    obtain ⟨N,D,h,_,_⟩ := h
    exact ⟨N,D,h⟩
  have zero : cl (∑ i, c i • f i) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr rat
  rw [map_sum] at zero
  simp only [map_smul] at zero
  apply Fintype.linearIndependent_iff.mp A.independent _ _ j
  simp_rw [sum_smul]
  rw [sum_comm]
  simp_rw [mul_smul,← smul_sum,A.class_eq]
  exact zero

theorem substituteGenerator (φ : K →+* F) (y : I → F)
    (value : ∀ i, HasSum (I4Descenso.Specialization.term φ (f i) (φ α)) (y i))
    (absolute : ∀ i, Summable (fun n => ‖placeTerm φ (φ α) (f i) n‖))
    {c : I → K} {k : K} (h : RegularValue (∑ i, c i • f i) α k) :
    A.substitute (ArticleI.affine c k) = 0 := by
  have inner (j : ↥B) : (∑ i, C (c i)*C (A.coordinate i j) : MvPolynomial ↥B K) = 0 := by
    simp_rw [← C_mul]
    rw [← map_sum C,A.generatorCoefficientZero h j,map_zero]
  have e : A.substitute (ArticleI.affine c k) = C ((∑ i, c i*A.offset i)-k) := by
    simp only [ArticleI.affine,substitute,map_sub,map_sum,map_mul,aeval_C,algebraMap_eq,aeval_X,row,mul_add,sum_add_distrib]
    simp_rw [mul_sum,← mul_assoc]
    rw [sum_comm (s:=univ) (t:=(univ : Finset ↥B))]
    have vanish : (∑ j : ↥B, ∑ i, C (c i)*C (A.coordinate i j)*X j : MvPolynomial ↥B K) = 0 := by
      exact sum_eq_zero fun j _ => by rw [← sum_mul,inner j,zero_mul]
    rw [vanish,add_zero]
  let : Algebra K F := φ.toAlgebra
  have zero : eval₂Hom φ y (ArticleI.affine c k) = 0 := by
    change aeval y (ArticleI.affine c k) = (0:F)
    simp only [ArticleI.affine,map_sub,map_sum,map_mul,aeval_C,aeval_X,sub_eq_zero]
    exact I4Descenso.Specialization.regularSum φ h
      (I4Descenso.Specialization.linearSum φ value c) (absoluteLinearValue φ absolute c)
  have ev := A.evaluatedSubstitute φ y value absolute (ArticleI.affine c k)
  rw [e,eval₂Hom_C,zero,← map_zero φ] at ev
  rw [e,φ.injective ev,map_zero]

theorem substitutionKernel (φ : K →+* F) (y : I → F)
    (value : ∀ i, HasSum (I4Descenso.Specialization.term φ (f i) (φ α)) (y i))
    (absolute : ∀ i, Summable (fun n => ‖placeTerm φ (φ α) (f i) n‖)) :
    RingHom.ker A.substitute.toRingHom = Ideal.span (generators f α) := by
  apply le_antisymm
  · intro P hp
    have e : A.substitute P = 0 := RingHom.mem_ker.mp hp
    simpa only [e,map_zero,sub_zero] using A.difference P
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨c,k,h,rfl⟩
    exact RingHom.mem_ker.mpr (A.substituteGenerator φ y value absolute h)
