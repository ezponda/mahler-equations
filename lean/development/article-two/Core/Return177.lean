import Core.Easy177
noncomputable section
namespace II177
open II106 II175 Polynomial A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]

variable [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
variable [Algebra K ℂ]
theorem cor11
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : scalar q l 1 hq (1-X) 1 f) :
    AlgebraicIndependent K (fun z : {n : ℕ // 0 < n ∧ Nat.Coprime n q} × ℕ =>
      value α f z.1.val z.2) := by
  have B (i : Unit) : weight (universal l q) i ((1,0) : K × K) l = 1 := by
    simp [weight,hp.out.ne_one,universal,exampleData,liftInt,liftP]
  have A (i : Unit) : weight (universal l q) i ((1,0) : K × K) 1 = 1-X := by
    simp [weight,universal,exampleData,liftInt,liftP]
  have H := project (universal l q) (1,0) j α hK hU hL hq cop (easyOne C hq cop)
    ha hz (by simp) (fun _ => rfl) (by intros;rw [B];simp)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => f)
    (by intro i g;rw [A,B];exact hf)
  exact H.comp (fun z => ⟨(),(),z⟩) (by intro a b e;simpa using e)

end II177

namespace II177
open II106 II175 Polynomial A152
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]
local instance : Nonempty Exponents := ⟨⟨1,one_pos⟩⟩
def familyEq (f : Sites → Exponents → PowerSeries K) :=
  ∀ c e, scalar 2 3 e.val (by decide)
    ((1+2*X)*(∑ r ∈ Finset.range c.val, (X:K[X])^r)^2) (1+X^c.val) (f c e)

theorem cor12
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : Sites → Exponents → PowerSeries K) (hf : familyEq f) :
    AlgebraicIndependent K (fun z : Label 2 (fun _ : Sites => Exponents) =>
      value α (f z.1 z.2.1) z.2.2.1.val z.2.2.2) := by
  have B (i : Sites) : weight many i ((1,3) : K × K) 3 = 1+X^i.val := by
    simp [weight,many,exampleData,liftInt,liftP]
  have A (i : Sites) : weight many i ((1,3) : K × K) 1 =
      (1+2*X)*(∑ r ∈ Finset.range i.val, (X:K[X])^r)^2 := by
    simp [weight,many,exampleData,liftInt,liftP,sigmaP,Polynomial.map_sum,map_ofNat]
    ring
  have h3 : ‖(3:L)‖ < 1 := by
    have h : ‖algebraMap ℚ_[3] L (3:ℚ_[3])‖ < 1 := by
      rw [norm_algebraMap']
      exact Padic.norm_p_lt_one (p := 3)
    simpa only [map_ofNat] using h
  refine project many (1,3) j α hK hU hL (by decide) (by decide) (easyMany C)
    ha hz (by simp [map_ofNat,h3]) (fun _ => rfl) ?_
    (fun _ _ => rfl) (fun _ _ => rfl) f ?_
  · intro i n hn
    rw [B,eval_add,eval_one,eval_pow,eval_X]
    intro e
    have hs : (α^n)^i.val = -1 := by linear_combination e
    have h := pow_lt_one₀ (pow_nonneg (norm_nonneg _) n) (pow_lt_one₀ (norm_nonneg _) hz hn.ne') i.property.1.ne'
    rw [← norm_pow,← norm_pow,← map_pow,← map_pow,hs,map_neg,map_one,norm_neg,norm_one] at h
    exact lt_irrefl _ h
  · intro i g
    rw [A,B]
    exact hf i g

set_option maxHeartbeats 600000 in
theorem evaluated
    (j : K →+* L) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (f : Sites → Exponents → PowerSeries K) (hf : familyEq f) :
    AlgebraicIndependent K (fun z : Sites × Exponents => value ((2:K)/3) (f z.1 z.2) 1 0) := by
  have H := cor12 j ((2:K)/3) hK hU hL
    (by norm_num [map_div₀,norm_div,map_ofNat,Complex.norm_ofNat]) (by norm_num [map_div₀,norm_div,map_ofNat,Complex.norm_ofNat]) f hf
  exact H.comp (fun z : Sites × Exponents => ⟨z.1,z.2,⟨1,by decide⟩,0⟩)
    (by rintro ⟨a,b⟩ ⟨c,d⟩ h;simpa using h)
end II177
