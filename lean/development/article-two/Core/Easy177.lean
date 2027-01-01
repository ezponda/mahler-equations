import Core.Project177
import Core.Family177
import Core.Poles177
noncomputable section
namespace II177
open Polynomial II106 II175
variable (k : Type) [Field k] [IsAlgClosed k]
theorem easyOne {l q : ℕ} [Fact l.Prime] [CharP k l] (hq : 2 ≤ q) (cop : Nat.Coprime q l) :
    Easy k (universal l q) := by
  obtain ⟨h,g⟩ := univ12 (l := l) k hq
  have a : ∀ i, red k ((universal l q).A i) = 1-X := by simp [universal,exampleData,reduce]
  have b : ∀ i, red k ((universal l q).B i) = 1 := by simp [universal,exampleData,reduce]
  refine ⟨fun i => ?_,by simpa only [a] using h,fun i => ?_,fun i => ?_⟩
  · rw [a,b,show (universal l q).D i = (universal l q).B i from rfl,b,mul_one,mul_one]
    intro e
    simpa using congrArg (eval (0:k)) e
  · rw [a,show (universal l q).D i = (universal l q).B i from rfl,b]
    exact g
  · exact univH3 k _ i (fun _ => redX k) (fun _ => rfl)
      (fun _ _ _ => Subsingleton.elim _ _) (a i) (b i) hq cop

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
theorem easyMany [CharP k 3] : Easy k many := by
  have a (i : Sites) : red k (many.A i) = fa k i := by
    simp [many,exampleData,reduce,fa,sigmaP,Polynomial.map_sum]
  have d (i : Sites) : red k (many.D i) = fd k i := by
    simp [many,exampleData,reduce,fd,sigmaP,Polynomial.map_sum]
  have b (i : Sites) : red k (many.B i) = 1+X^(i:ℕ) := by simp [many,exampleData,reduce]
  refine ⟨fun i => ?_,?_,fun i => ?_,fun i => ?_⟩
  · rw [a,b,d]
    refine mul_ne_zero (mul_ne_zero (fa_ne k i.property.2) ?_) (fd_ne k i.property.2)
    intro e
    simpa [zero_pow i.property.1.ne'] using congrArg (eval (0:k)) e
  · simp only [a]
    exact familyH1 k (fun i : Sites => i.val) Subtype.val_injective
      (fun i => i.property.1) (fun i => i.property.2)
  · rw [a,d]
    exact familyH2 k i.property.2
  · exact familyH3 k _ i (fun _ => redX k) (fun _ => rfl) Subtype.val_injective
      i i.property.1 i.property.2 (a i) (b i)
end II177
