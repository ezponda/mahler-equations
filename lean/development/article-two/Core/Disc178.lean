import Core.Return177
noncomputable section
namespace II178
open Polynomial II106 II175 II177 A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]

def coupled : Data 3 2 Unit (fun _ => Unit) :=
  exampleData 3 2 (fun _ => 1-X) (fun _ => 1+X) (fun _ => X) (fun _ _ => 1) (by simp)

theorem easy (k : Type) [Field k] [CharP k 3] [IsAlgClosed k] : Easy k coupled := by
  have a (i : Unit) : red k (coupled.A i) = 1-X := by simp [coupled,exampleData,reduce]
  have b (i : Unit) : red k (coupled.B i) = 1+X := by simp [coupled,exampleData,reduce]
  have d (i : Unit) : red k (coupled.D i) = X := by simp [coupled,exampleData,reduce]
  have E := familyH2 k (c := 1) (by decide)
  simp [fa,fd] at E
  refine ⟨fun i => ?_,?_,fun i => by rw [a,d];exact E,fun i => ?_⟩
  · rw [a,b,d]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) X_ne_zero <;> intro e <;>
      simpa using congrArg (eval (0:k)) e
  · simp only [a]
    exact (univ12 (l := 3) k (q := 2) (by decide)).1
  · exact familyH3 k _ i (fun _ => redX k) (fun _ => rfl)
      (fun _ _ _ => Subsingleton.elim _ _) 1 one_pos (by decide) (by simp [a]) (by simp [b])

def node (K : Type) [Field K] : K × K := (1,303/79)
def Eqn (f : PowerSeries K) := scalar 2 3 1 (by decide) (1+Polynomial.C (224/79)*X) (1+X) f
theorem short (K : Type) [Field K] [CharZero K] (i : Unit) : weight coupled i (node K) 1 = 1+Polynomial.C (224/79)*X := by
    simp [weight,coupled,exampleData,liftInt,liftP,node]
    rw [show (303:K)/79 = 224/79+1 by norm_num,map_add,map_one]
    ring
theorem long (K : Type) [Field K] (i : Unit) [CharZero K] : weight coupled i (node K) 3 = 1+X := by
  simp [weight,coupled,exampleData,liftInt,liftP,node]

theorem allowed (j : K →+* L) : ‖j (node K).1‖ = 1 ∧ ‖j (node K).2‖ < 1 := by
  have a : ‖(303:ℚ_[3])‖ < 1 := by
    simpa using (Padic.norm_natCast_lt_one_iff (p := 3) (n := 303)).mpr (by decide)
  have b : ‖(79:ℚ_[3])‖ = 1 := by
    simpa using (Padic.norm_natCast_eq_one_iff (p := 3) (n := 79)).mpr (by decide)
  have h : ‖algebraMap ℚ_[3] L (303/79)‖ < 1 := by
    rw [norm_algebraMap',norm_div,b,div_one]
    exact a
  simp only [node,map_one,norm_one,true_and,map_div₀,map_ofNat]
  simpa only [map_div₀,map_ofNat] using h

theorem independent
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : Eqn f) :
    AlgebraicIndependent K (fun z : Label 2 (fun _ : Unit => Unit) =>
      value α f z.2.2.1.val z.2.2.2) := by
  refine project coupled (node K) j α hK hU hL (by decide) (by decide) (easy C)
    ha hz (allowed j) (fun _ => rfl) ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => f) ?_
  · intro i n hn
    rw [long,eval_add,eval_one,eval_X]
    intro e
    have hs : α^n = -1 := by linear_combination e
    have h := pow_lt_one₀ (norm_nonneg _) hz hn.ne'
    rw [← norm_pow,← map_pow,hs,map_neg,map_one,norm_neg,norm_one] at h
    exact lt_irrefl _ h
  · intro i g
    rw [short,long]
    exact hf
end II178
