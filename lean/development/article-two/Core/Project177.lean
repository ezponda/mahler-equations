import Core.Special177
import Core.Scalar177
noncomputable section
namespace II177
open II106 II175 Polynomial A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]

variable [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
theorem project (t : Data l q I G) (x : K × K)
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (e : Easy C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (hx : ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (more : ∀ i, t.more i = ∅)
    (long : ∀ i, ∀ n : ℕ, 0 < n → (weight t i x l).eval (α^n) ≠ 0)
    (p : ∀ i g, t.p i g = X) (a : ∀ i g, t.a i g = 1)
    (f : ∀ i, G i → PowerSeries K)
    (hf : ∀ i g, scalar q l (t.b i g) hq (weight t i x 1) (weight t i x l) (f i g)) :
    AlgebraicIndependent K (fun z : Label q G => value α (f z.1 z.2.1) z.2.2.1.val z.2.2.2) := by
  choose F sol using fun i g => (II107.unique t i x g hq).exists
  have E : (fun i g => II105.hassePair 0 0 (F i g)) = f := by
    funext i g
    exact scalar_unique _ _ _ hq _ _ _ _ (ofSolves t i g x hq (more i) (p i g) (a i g)
      _ (sol i g)) (hf i g)
  rw [← E]
  exact specialize t x j α hK hU hL hq cop e ha hz hx more long F sol

theorem univ12 (k : Type) [Field k] [CharP k l] [IsAlgClosed k] (hq : 2 ≤ q) :
    H1 l q (fun _ : Unit => (1-X : k[X])) ∧ H2 l q (1-X : k[X]) 1 := by
  have per : Periodic q (1:kˣ) := ⟨1,one_pos,by simp⟩
  have eq (y : kˣ) (e : (1-X : k[X]).eval (y:k) = 0) : y = 1 := by
    simp only [eval_sub,eval_one,eval_X,sub_eq_zero] at e
    exact Units.ext e.symm
  have free : Free q (1-X : k[X]) 1 := by
    refine ⟨per,by simp,fun y h e => h.1 ?_⟩
    rwa [eq y e]
  have mult : rootMultiplicity (1:k) (1-X : k[X]) = 1 := by
    have h : (1-X:k[X]) = (-1)*(X-Polynomial.C 1) := by simp
    rw [h,rootMultiplicity_mul (by
      rw [← h]
      intro e
      simpa using congrArg (eval (0:k)) e),rootMultiplicity_X_sub_C_self,
      rootMultiplicity_eq_zero (show ¬ IsRoot (-1:k[X]) 1 by simp [IsRoot])]
  constructor
  · apply singleCycles hq _ (fun _ => 1)
    intro i
    exact ⟨1,per,by simp,orderOf_one,fun y _ h => by rw [eq y h,orderOf_one]⟩
  · exact ⟨⟨1,free,by simp [mult]⟩,⟨1,free,by simp [mult]⟩⟩
end II177
