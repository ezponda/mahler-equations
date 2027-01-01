import ArticleOne.I4ContactoUpper
import Exact.PeriodBasis
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

def Blend (N : I → L → MvPolynomial S K) (j : L) :=
  Fintype.linearCombination K (fun i => N i j)

def slowSpaceRows (x : S) (W : WeightFn S) (D : MvPolynomial S K)
    (N : I → L → MvPolynomial S K) : Submodule K (I → K) where
  carrier := {w | ∃ B, Slow x W B ∧ ∀ j, D ∣ B * Blend N j w}
  zero_mem' := ⟨1,by simp [Slow],by simp⟩
  add_mem' := by
    rintro u v ⟨P,p,h⟩ ⟨Q,q,k⟩
    refine ⟨P*Q,slowMul x W _ _ p q,?_⟩
    intro j
    rw [map_add,mul_add,mul_assoc,mul_left_comm P Q (Blend N j u),mul_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (h j) _) (dvd_mul_of_dvd_right (k j) _)
  smul_mem' := by
    rintro a u ⟨P,p,h⟩
    refine ⟨P,p,?_⟩
    intro j
    obtain ⟨b,e⟩ := h j
    exact ⟨a • b,by rw [map_smul,mul_smul_comm,e,mul_smul_comm]⟩

lemma collectSlow (x : S) (W : WeightFn S) (D : MvPolynomial S K)
    (N : I → L → MvPolynomial S K) {Y : Type} [Fintype Y] (y : Y → I → K)
    (h : ∀ i, y i ∈ slowSpaceRows x W D N) :
    ∃ B, Slow x W B ∧ ∀ i j, D ∣ B * Blend N j (y i) := by
  choose B s d using (show ∀ i, ∃ B, Slow x W B ∧ ∀ j, D ∣ B * Blend N j (y i) from h)
  refine ⟨∏ i, B i,?_,fun i j => (d i j).trans (mul_dvd_mul_right (dvd_prod_of_mem B (mem_univ i)) _)⟩
  suffices ∀ t : Finset Y, Slow x W (∏ i ∈ t, B i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [Slow]
  | @insert a t ha ih => rw [prod_insert ha]; exact slowMul x W _ _ (s a) ih
