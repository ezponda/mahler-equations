import Core.Disc178
import Core.Eval178
noncomputable section
namespace II178
open Polynomial II106 II175 II177 A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]

def V (f : PowerSeries K) (z : K) := value z f 1 0
def a (z : K) := 1+224/79*z
def b (z : K) := 1+z
def middle (z : K) := a z*b (z^2)+b z*a (z^6)
def first (z : K) := a z*a (z^2)
def last (z : K) := b z*b (z^6)
def rest (z : K) := z/(1-z)+a z*(z^2/(1-z^2))+b z*(z^6/(1-z^6))

theorem step (f : PowerSeries K) (hf : Eqn f) (z : K) (hz : ‖algebraMap K ℂ z‖ < 1) :
    V f z = algebraMap K ℂ (z/(1-z)) + algebraMap K ℂ (a z)*V f (z^2) +
      algebraMap K ℂ (b z)*V f (z^6) := by
  have H := evalScalar coupled () () (node K) rfl rfl rfl rfl f
    (by rw [short,long];exact hf) z hz
  simpa only [short,long,eval_add,eval_one,eval_mul,eval_C,eval_X,a,b,V] using H

theorem two (f : PowerSeries K) (hf : Eqn f) (z : K) (hz : ‖algebraMap K ℂ z‖ < 1) :
    V f z = algebraMap K ℂ (rest z) + algebraMap K ℂ (first z)*V f (z^4) +
      algebraMap K ℂ (middle z)*V f (z^12) + algebraMap K ℂ (last z)*V f (z^36) := by
  have h (n : ℕ) (p : n ≠ 0) : ‖algebraMap K ℂ (z^n)‖ < 1 := by
    rw [map_pow,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz p
  rw [step f hf z hz,step f hf _ (h 2 (by decide)),step f hf _ (h 6 (by decide))]
  simp only [← pow_mul,rest,first,middle,last,map_add,map_mul]
  norm_num
  ring

def tags : Fin 3 → Label 2 (fun _ : Unit => Unit) :=
  ![⟨(),(),⟨1,by decide⟩,0⟩,⟨(),(),⟨3,by decide⟩,0⟩,⟨(),(),⟨9,by decide⟩,0⟩]
theorem tagsInj : Function.Injective tags := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem coordinates
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : Eqn f) :
    AlgebraicIndependent K ![V f (α^4),V f (α^12),V f (α^36)] := by
  have H := (independent j (α^4) hK hU hL
    (by rw [map_pow,norm_pow]; exact pow_pos ha _)
    (by rw [map_pow,norm_pow];exact pow_lt_one₀ (norm_nonneg _) hz (by decide)) f hf).comp tags tagsInj
  convert H using 1
  funext i
  fin_cases i <;> simp [tags,V,value,← pow_mul,← mul_assoc]
end II178
