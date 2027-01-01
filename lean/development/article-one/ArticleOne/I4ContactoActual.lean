import ArticleOne.I4ContactoFixedOrderByGrlex
import ArticleOne.I4ContactoOrder
import Exact.Translate
import Exact.Candidates
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I]

structure Prefix (τ : I → Series) (H d : ℕ) where
  D : Polynomial K
  N : I → Polynomial K
  m : ℕ
  unit : D.eval 0 ≠ 0
  deg : D.natDegree ≤ m
  nums : ∀ i, (N i).natDegree ≤ m
  frac : ∀ i, (D : Series) * τ i = (N i : Series)
  room : m*d ≤ H

def GapOrder (f : I → Series) (d J : ℕ) :=
  ∀ {H G : ℕ}, G < H → ∀ {τ : I → Series}, Prefix τ H d →
    ∀ {E : List ℤ}, (∀ x ∈ E, 0 ≤ x ∧ x ≤ H) →
    ∀ {L m : ℕ} {P : Form I}, P ≠ 0 → Offer E L m d P →
    let U := aeval (formalInputs f τ) P
    ∃ w, w+G < J*H ∧ (∀ j < w, PowerSeries.coeff j U = 0) ∧ PowerSeries.coeff w U ≠ 0

theorem actualorder (hs : PrimeSet S) (f : I → Series) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (d : ℕ) :
    ∃ J₀, ∀ J ≥ J₀, GapOrder f d J := by
  obtain ⟨C,locate⟩ := fixedorderByGrlexMinors hs I f sol li d
  refine ⟨3*C+1,?_⟩
  intro J hJ H G gh τ r E ran L m P nz off U
  obtain ⟨Q,nq,deg,val⟩ := clearOffer f r.unit r.deg r.nums r.frac ran off nz
  obtain ⟨j,hj,h⟩ := locate _ Q nq deg
  rw [val,PowerSeries.coeff_mul] at h
  obtain ⟨⟨b,w⟩,mem,t⟩ := exists_ne_zero_of_sum_ne_zero h
  have le : b+w = j := mem_antidiagonal.mp mem
  obtain ⟨i,l,zero,ne,_⟩ := earliest (le_refl w) (show PowerSeries.coeff w U ≠ 0 from right_ne_zero_of_mul t)
  refine ⟨i,?_,zero,ne⟩
  have := r.room
  have a := Nat.mul_le_mul_left C (show H+r.m*d+1 ≤ 3*H by omega)
  have e := Nat.mul_le_mul_right H hJ
  nlinarith
