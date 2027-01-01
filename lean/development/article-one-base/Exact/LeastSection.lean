import Exact.Targets
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-! Simultaneous cancellation over the full polynomial alphabet. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {T : Alphabet} {ι : Type} [Fintype ι]

theorem leastClearing {P : MvPolynomial T K} (hp : P ≠ 0) (A : ι → MvPolynomial T K) :
    ∃ D U, P = D*U ∧ (∀ i, U ∣ A i) ∧
      ∀ B, (∀ i, P ∣ B*A i) → D ∣ B := by
  let _ : NormalizedGCDMonoid (MvPolynomial T K) := Classical.choice inferInstance
  let F : Option ι → MvPolynomial T K := fun o => o.elim P A
  let U := Finset.univ.gcd F
  have div (i : Option ι) : U ∣ F i := Finset.gcd_dvd (Finset.mem_univ _)
  obtain ⟨D,e⟩ := show U ∣ P from div none
  rw [mul_comm] at e
  have nz : U ≠ 0 := right_ne_zero_of_mul (e ▸ hp : D*U ≠ 0)
  refine ⟨D,U,e,fun i => div (some i),fun B h => ?_⟩
  apply (mul_dvd_mul_iff_right nz).mp
  rw [← e]
  apply dvd_trans _ (Finset.gcd_mul_left' Finset.univ F B).dvd
  apply Finset.dvd_gcd
  rintro (_|i) _
  · exact dvd_mul_left P B
  exact h i

theorem sectionUnit (x : T) {D B : MvPolynomial T K} (dvd : D ∣ B)
    (cong : X x ∣ 1-B) : ∃ c : K, c ≠ 0 ∧ X x ∣ C c-D := by
  let E : MvPolynomial T K →ₐ[K] MvPolynomial T K :=
    aeval (fun y => if y = x then 0 else X y)
  have ex : E (X x) = 0 := by simp [E]
  have eb : E B = 1 := by
    obtain ⟨r,h⟩ := cong
    have e := congrArg E h
    rw [map_sub,map_one,map_mul,ex,zero_mul,sub_eq_zero] at e
    exact e.symm
  have u := map_dvd E dvd
  rw [eb,← isUnit_iff_dvd_one] at u
  obtain ⟨c,nz,v⟩ := isUnit_iff_eq_C_of_isReduced.mp u
  refine ⟨c,nz.ne_zero,?_⟩
  rw [← v]
  clear v dvd u
  induction D using MvPolynomial.induction_on with
  | C a => simp [E]
  | add P Q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X P y ih =>
    rw [map_mul]
    by_cases h : y = x
    · rw [h,ex,mul_zero,zero_sub]
      exact ⟨-P,by ring⟩
    rw [show E (X y) = X y by simp [E,h],← sub_mul]
    exact dvd_mul_of_dvd_left ih _

theorem leastSection (x : T) {P : MvPolynomial T K} (hp : P ≠ 0)
    (A : ι → MvPolynomial T K)
    (sec : ∃ B, (X x ∣ 1-B) ∧ ∀ i, P ∣ B*A i) :
    ∃ D U, P = D*U ∧ (X x ∣ 1-D) ∧ (∀ i, U ∣ A i) ∧
      ∀ B, (∀ i, P ∣ B*A i) → D ∣ B := by
  obtain ⟨D,U,e,d,l⟩ := leastClearing hp A
  obtain ⟨B,h,b⟩ := sec
  obtain ⟨c,nz,g⟩ := sectionUnit x (l B b) h
  have one : (C c⁻¹ : MvPolynomial T K)*C c = 1 := by rw [← map_mul,inv_mul_cancel₀ nz,map_one]
  refine ⟨C c⁻¹*D,C c*U,?_,?_,?_,?_⟩
  · rw [mul_mul_mul_comm,one,one_mul,e]
  · rw [← one,← mul_sub]
    exact dvd_mul_of_dvd_right g _
  · intro i
    apply dvd_trans _ (d i)
    exact ⟨C c⁻¹, by rw [mul_right_comm,mul_comm (C c),one,one_mul]⟩
  intro Q a
  apply dvd_trans _ (l Q a)
  exact ⟨C c, by rw [mul_right_comm,one,one_mul]⟩
end ArticleI
