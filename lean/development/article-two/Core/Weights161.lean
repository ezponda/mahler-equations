import Core.Top161
import Core.RatJump161
noncomputable section
namespace II161
open II106 II154 II157 II159 II119
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {T : Tags N G} {d : Pair l j T J}

def wt (C : Type) [Field C] (m : ℕ) (p : Polynomial ℚ) : RatFunc C :=
  (red C p).eval₂ RatFunc.C (RatFunc.X^m)

theorem wt_ne (C : Type) [Field C] (m : ℕ) (p : Polynomial ℚ)
    (hm : 0 < m) (h : red C p ≠ 0) : wt C m p ≠ 0 := by
  intro e
  exact ((RatFunc.transcendental_X (K:=C)).pow hm) ⟨red C p,h,e⟩

variable (C : Type) [Field C] [Algebra (ZMod l) C] [CharP C l]
theorem shortTop (i : I) (m k : ℕ) (a b : Rect d.P d.Q) (h : a.2.val ≤ b.2.val) :
    atSite C l j m (factor t d i k a (top (short t i) b)) =
    if a=b then wt C m (t.A i) * (q:RatFunc C)^k else 0 := by
  have hn : b.2.val+1 ≠ a.2.val := by omega
  rw [factorTop,atSite,Polynomial.map_mul,one C j t i d.P d.Q _ rfl,nilShift C (d:=d)]
  by_cases ha : a = b <;>
    simp [ha,short,Polynomial.eval₂_mul,wt,hn]
  left
  exact (map_pow (Polynomial.eval₂RingHom RatFunc.C (RatFunc.X^m : RatFunc C)) (q:Polynomial C) k).trans
    (congrArg (fun x : RatFunc C => x^k) (map_natCast _ q))

theorem farTop (i : I) (m k : ℕ) (a b : Rect d.P d.Q) :
    atSite C l j m (factor t d i k a (top (far t i) b)) =
    if a.2=b.2 ∧ k=0 then RatFunc.C (redCoeffs l j C (mulX d.P a.1 b.1)) *
      wt C m (t.B i) else 0 := by
  rw [factorTop,atSite,Polynomial.map_mul,long C j t i d.P d.Q _ rfl]
  by_cases ha : a.2 = b.2 <;> by_cases hk : k = 0 <;>
    simp [ha,hk,far,Polynomial.eval₂_mul,wt,CharP.cast_eq_zero]
end II161
