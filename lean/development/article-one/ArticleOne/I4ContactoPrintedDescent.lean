import ArticleOne.I4ContactoDescentMinors
import Exact.SeriesDescent

open ArticleI Finset Matrix MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section

/-- The two row budgets in the printed descent have exponent one less than the inputs. -/
theorem descentCountExponents (a r : ℕ) (pr : 0 < r) :
    (a+1)*r = (a+1)*(r-1)+a+1 ∧ r*((r+1)-1) = (r+1)*(r-1)+1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pr.ne'
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
  constructor <;> ring

theorem descentCountAtLargeDegree (C b : ℕ) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ C*(ℓ+1)^b < ℓ^(b+1) := by
  let ℓ := C*2^b+1
  have pℓ : 0 < ℓ := by unfold ℓ; omega
  refine ⟨ℓ,pℓ,?_⟩
  have le : ℓ+1 ≤ 2*ℓ := by omega
  calc
    C*(ℓ+1)^b ≤ C*(2*ℓ)^b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _)
    _ = (C*2^b)*ℓ^b := by rw [mul_pow,mul_assoc]
    _ < ℓ*ℓ^b := Nat.mul_lt_mul_of_pos_right (by unfold ℓ; omega) (by positivity)
    _ = ℓ^(b+1) := by rw [pow_succ,mul_comm]

/-- Difference monomials remain independent over the coefficient ring of the slow variables. -/
def descentDifferenceEmbedding (R : Type) [CommRing R] (k r : ℕ) :
    MvPolynomial (Blocks k r) R →ₐ[R] MvPolynomial (Blocks (k+1) r) R :=
  aeval fun i => X (i.1.succ,i.2) - X (0,i.2)

theorem descentDifferenceEmbedding_injective (R : Type) [CommRing R] (k r : ℕ) :
    Function.Injective (descentDifferenceEmbedding R k r) := by
  let back : MvPolynomial (Blocks (k+1) r) R →ₐ[R] MvPolynomial (Blocks k r) R :=
    aeval fun j => Fin.cases 0 (fun i => X (i,j.2)) j.1
  have eq : back.comp (descentDifferenceEmbedding R k r) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [back,descentDifferenceEmbedding]
  have inverse : Function.LeftInverse back (descentDifferenceEmbedding R k r) := by
    intro P
    exact DFunLike.congr_fun eq P
  exact inverse.injective

/-- Certified remainder columns give a nonzero combination with its common
denominator still in the original polynomial ideal. -/
theorem minorEliminationFromRemainders {I J R A : Type} [Fintype I] [Fintype J]
    [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
    (M : Matrix J I R) (more : Fintype.card J < Fintype.card I)
    (Q : Ideal A) (D : A) (input : I → A) (row : J → A)
    (independent : LinearIndependent R input)
    (remainder : ∀ i, D*input i-∑ j, (M j i) • row j ∈ Q) :
    ∃ (t : ℕ) (rows : Fin t ↪ J) (cols : Fin (t+1) ↪ I),
      let P := ∑ l : Fin (t+1), descentCofactor M rows cols l • input (cols l)
      P ≠ 0 ∧ D*P ∈ Q := by
  obtain ⟨t,rows,cols,nz,depend⟩ := signedMinorDependence M more
  let c := descentCofactor M rows cols
  refine ⟨t,rows,cols,?_⟩
  dsimp only
  constructor
  · intro zero
    exact nz (Fintype.linearIndependent_iff.mp
      (independent.comp cols cols.injective) c zero (Fin.last t))
  · have term : ∑ l : Fin (t+1), c l • (D*input (cols l)-∑ j, (M j (cols l)) • row j) ∈ Q :=
      Ideal.sum_mem Q fun l _ =>
        by rw [Algebra.smul_def]; exact Ideal.mul_mem_left Q _ (remainder (cols l))
    have vanishes : ∑ l : Fin (t+1), c l • (∑ j, M j (cols l) • row j) = 0 := by
      simp only [smul_sum,smul_smul]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      rw [← sum_smul,depend j,zero_smul]
    rw [show ∑ l : Fin (t+1), c l • (D*input (cols l)-∑ j, (M j (cols l)) • row j) =
        D*(∑ l : Fin (t+1), c l • input (cols l)) by
      simp only [smul_sub,sum_sub_distrib,vanishes,sub_zero,mul_smul_comm,Finset.mul_sum]] at term
    exact term

/-- Ideal membership gives the full algebraic identity with polynomial multipliers. -/
theorem descentIdealIdentity {I A : Type} [Fintype I] [CommRing A] (equation : I → A)
    {D P : A} (inIdeal : D*P ∈ Ideal.span (Set.range equation)) :
    ∃ L : I → A, D*P = ∑ i, L i * equation i := by
  obtain ⟨L,hL⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp inIdeal
  exact ⟨L,hL.symm⟩

/-- Mapping an unevaluated ideal identity to the precision ideal is the common
last step of the printed proof and the proof by truncation. -/
theorem precisionOfDescentIdeal {A I : Type} [CommRing A] [Algebra K A]
    (φ : A →ₐ[K] Series) (equation : I → A) {D P : A} {n i j : ℕ}
    (small : ∀ a, φ (equation a) ∈ precision n)
    (inIdeal : D*P ∈ Ideal.span (Set.range equation))
    (dCoeff : PowerSeries.coeff i (φ D) ≠ 0) (pCoeff : PowerSeries.coeff j (φ P) ≠ 0) :
    n ≤ i+j := by
  have into : Ideal.span (Set.range equation) ≤ Ideal.comap φ.toRingHom (precision n) :=
    Ideal.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact small a)
  have e : φ (D*P) ∈ precision n := into inIdeal
  rw [map_mul] at e
  exact productPrecision dCoeff pCoeff e

/-- Evaluation and reduction to a precision quotient do not reflect the original ideal. -/
theorem precisionDoesNotReflectIdeal (n : ℕ) :
    let φ := Polynomial.aeval (R:=K) (PowerSeries.X : Series)
    φ ((Polynomial.X : Polynomial K)^n) ∈ precision n ∧
      (Polynomial.X : Polynomial K)^n ∉ (⊥ : Ideal (Polynomial K)) := by
  constructor
  · rw [map_pow,Polynomial.aeval_X]
    exact Ideal.subset_span (by simp)
  · simpa only [Ideal.mem_bot] using pow_ne_zero n (Polynomial.X_ne_zero (R:=K))

end
end I4Contacto
