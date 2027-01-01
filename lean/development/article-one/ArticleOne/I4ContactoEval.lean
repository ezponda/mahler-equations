import ArticleOne.I4ContactoPlace
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type}
def placeTerm (φ : K →+* F) (z : F) (f : Series) (n : ℕ) :=
  φ (PowerSeries.coeff n f)*z^n
def Absolute (φ : K →+* F) (z : F) (f : Series) (y : F) :=
  HasSum (placeTerm φ z f) y ∧ Summable (fun n => ‖placeTerm φ z f n‖)
variable {φ : K →+* F} {z y v : F} {f g : Series}

lemma Absolute.mul (a : Absolute φ z f y) (b : Absolute φ z g v) :
    Absolute φ z (f*g) (y*v) := by
  have eq : placeTerm φ z (f*g) = fun n => ∑ ij ∈ antidiagonal n, placeTerm φ z f ij.1 * placeTerm φ z g ij.2 := by
    funext n
    unfold placeTerm
    rw [PowerSeries.coeff_mul,map_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    have e : i.1+i.2=n := mem_antidiagonal.mp hi
    rw [← e,map_mul,pow_add]
    ring
  rw [Absolute,eq,← a.1.tsum_eq,← b.1.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm a.2 b.2]
  have s := summable_norm_sum_mul_antidiagonal_of_summable_norm a.2 b.2
  exact ⟨s.of_norm.hasSum,s⟩

omit [CompleteSpace F] in
lemma Absolute.add (a : Absolute φ z f y) (b : Absolute φ z g v) :
    Absolute φ z (f+g) (y+v) := by
  have eq : placeTerm φ z (f+g) = fun n => placeTerm φ z f n + placeTerm φ z g n := by
    funext n; simp [placeTerm,add_mul]
  rw [Absolute,eq]
  exact ⟨a.1.add b.1,Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_add_le _ _) (a.2.add b.2)⟩

omit [CompleteSpace F] in
lemma Absolute.single (i : ℕ) (h : placeTerm φ z f i = y)
    (t : ∀ j, j ≠ i → placeTerm φ z f j = 0) : Absolute φ z f y := by
  rw [← h]
  exact ⟨hasSum_single i t,(hasSum_single i (f := fun n => ‖placeTerm φ z f n‖)
    (fun j ne => by simp [t j ne])).summable⟩

theorem evalSeries (φ : K →+* F) (α : K) (f τ : I → Series) (y : I → F) (v : I → K)
    (converge : ∀ i, Absolute φ (φ α) (f i-τ i) (y i-φ (v i))) (P : Form I) :
    Absolute φ (φ α) (aeval (formalInputs f τ) P)
      (eval₂Hom φ y (bind₁ (specialInputs α v) P)) := by
  rw [eval₂Hom_bind₁]
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,eval₂Hom_C]
    apply Absolute.single 0
    · simp [placeTerm,PowerSeries.algebraMap_apply]
    · intro j ne
      simp [placeTerm,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,ne,Ne.symm ne]
  | add P Q a b => rw [map_add,map_add]; exact a.add b
  | mul_X P i a =>
    simp only [map_mul,aeval_X,eval₂Hom_X]
    apply a.mul
    cases i with
    | none =>
      simp only [formalInputs,specialInputs,eval₂Hom_C]
      apply Absolute.single 1
      · simp [placeTerm]
      · intro j ne
        simp [placeTerm,PowerSeries.coeff_X,ne,Ne.symm ne]
    | some i =>
      simp [formalInputs,specialInputs]
      exact converge i
