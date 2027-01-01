import Core.Return177
import Core.Rank178
import Core.Eval178
noncomputable section
namespace II178
open II106 II175 II177 Polynomial A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]
def data13 : Data 3 2 Unit (fun _ => Unit) :=
  exampleData 3 2 (fun _ => (1-X)*(1-3*X)) (fun _ => 1-27*X) (fun _ => 1) (fun _ _ => 1) (by simp)

theorem easy13 (k : Type) [Field k] [IsAlgClosed k] [CharP k 3] : Easy k data13 := by
  obtain ⟨h,g⟩ := univ12 (l := 3) (q := 2) k (by decide)
  have e : (3:k[X]) = 0 := by simpa using CharP.cast_eq_zero (k[X]) 3
  have e' : (27:k[X]) = 0 := by rw [show (27:k[X]) = 3*9 by norm_num,e,zero_mul]
  have a : ∀ i, red k (data13.A i) = 1-X := by simp [data13,exampleData,reduce,e]
  have b : ∀ i, red k (data13.B i) = 1 := by simp [data13,exampleData,reduce,e']
  have d : ∀ i, red k (data13.D i) = 1 := by simp [data13,exampleData,reduce]
  refine ⟨fun i => ?_,by simpa only [a] using h,fun i => ?_,fun i => ?_⟩
  · rw [a,b,d,mul_one,mul_one]
    intro E
    simpa using congrArg (eval (0:k)) E
  · rw [a,d]
    exact g
  · exact univH3 k _ i (fun _ => redX k) (fun _ => rfl)
      (fun _ _ _ => Subsingleton.elim _ _) (a i) (b i) (by decide) (by decide)

omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ] in
theorem A13 (i : Unit) : weight data13 i ((1,0) : K × K) 1 = (1-X)*(1-3*X) := by
  simp [weight,data13,exampleData,liftInt,liftP]
omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ] in
theorem B13 (i : Unit) : weight data13 i ((1,0) : K × K) 3 = 1-27*X := by
  simp [weight,data13,exampleData,liftInt,liftP]

set_option maxHeartbeats 800000 in
theorem endpoint
    (j : K →+* L) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (f : PowerSeries K) (hf : scalar 2 3 1 (by decide) ((1-X)*(1-3*X)) (1-27*X) f) :
    Transcendental K (value ((1:K)/3) f 6 0) := by
  have H := project data13 (1,0) j (((1:K)/3)^6) hK hU hL (by decide) (by decide) (easy13 C)
    (by norm_num [map_div₀,norm_div,norm_pow,map_ofNat,Complex.norm_ofNat])
    (by norm_num [map_div₀,norm_div,norm_pow,map_ofNat,Complex.norm_ofNat])
    (by simp) (fun _ => rfl) (by
      intro i n hn
      rw [B13,eval_sub,eval_one,eval_mul,eval_ofNat,eval_X]
      intro e
      have he := congrArg (fun x => ‖algebraMap K ℂ x‖) (sub_eq_zero.mp e)
      norm_num [map_div₀,norm_div,norm_mul,norm_pow,map_ofNat,Complex.norm_ofNat] at he
      have le := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/729 by norm_num) (by norm_num) hn
      norm_num at le
      linarith)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => f)
    (by intro i g;rw [A13,B13];exact hf)
  simpa [value,pow_mul] using H.transcendental ⟨(),(),⟨1,by decide⟩,0⟩

set_option maxHeartbeats 800000 in
omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] in
theorem identities (f : PowerSeries K)
    (hf : scalar 2 3 1 (by decide) ((1-X)*(1-3*X)) (1-27*X) f) :
    value ((1:K)/3) f 1 0 = algebraMap K ℂ (1/2) + algebraMap K ℂ (-8) * value ((1:K)/3) f 6 0 ∧
    value ((1:K)/3) f 3 0 = algebraMap K ℂ (1/26) + algebraMap K ℂ (208/243) * value ((1:K)/3) f 6 0 := by
  have E := evalScalar data13 () () (1,0) rfl rfl rfl rfl f (by rw [A13,B13]; exact hf)
  have e := E (1/3) (by norm_num [map_div₀,map_ofNat,norm_div,Complex.norm_ofNat])
  have d := E ((1/3)^3) (by norm_num [map_div₀,map_ofNat,norm_div,Complex.norm_ofNat])
  rw [A13,B13] at e d
  rw [← pow_mul] at d
  have t (n : ℕ) : value (((1:K)/3)^n) f 1 0 = value ((1:K)/3) f n 0 := by simp [value,pow_mul]
  rw [t 6] at e
  rw [t,t] at d
  norm_num [map_ofNat,map_div₀] at e d ⊢
  exact ⟨e,d⟩

theorem collision
    (j : K →+* L) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (f : PowerSeries K) (hf : scalar 2 3 1 (by decide) ((1-X)*(1-3*X)) (1-27*X) f) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      ![value ((1:K)/3) f 1 0,value ((1:K)/3) f 3 0])) = 1 := by
  obtain ⟨e,d⟩ := identities f hf
  exact rankTwo _ _ _ (-8:K) (208/243) (1/2) (1/26) (endpoint j hK hU hL f hf) e d (by norm_num)

end II178
