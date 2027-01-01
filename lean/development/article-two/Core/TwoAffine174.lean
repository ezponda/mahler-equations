import Core.TwoStable174
import Core.TwoProjection174
namespace II174
open II155
variable {C : Type} [Field C] {q m : ℕ} {hm : 0 < m} {w : Setup C q}

/-- Average-free descent. It does not divide by the ramification index. -/
theorem affine (stable : StableTwo w m hm) (a b : RatFunc C) (ha : a ≠ 0) (f : O C)
    (eq : w.σ f = rho w m hm a * f + rho w m hm b) :
    ∃ r : RatFunc C, II106.sig q r = a * r + b := by
  let ρ := rho w m hm
  have mem : (letI := ρ.toAlgebra
              f ∈ IntermediateField.adjoin (RatFunc C) ({w.σ f} : Set (O C))) := by
    let inst := ρ.toAlgebra
    let S := IntermediateField.adjoin (RatFunc C) ({w.σ f} : Set (O C))
    have den : ρ a ≠ 0 := (map_ne_zero ρ).mpr ha
    have e : f = (w.σ f - ρ b) / ρ a := by
      rw [eq,add_sub_cancel_right,mul_comm]
      exact (mul_div_cancel_right₀ _ den).symm
    change f ∈ S
    rw [e]
    exact (show (w.σ f - ρ b) / ρ a ∈ S from S.div_mem
      (S.sub_mem (IntermediateField.mem_adjoin_simple_self _ _) (S.algebraMap_mem b))
      (S.algebraMap_mem a))
  obtain ⟨e,ξ,τ,pos,cop,con,ind,move,rep,_⟩ := stable f mem
  have h : Ramified ρ τ e := ⟨pos,fun c => (rho_C w m hm c).trans (con c).symm,
    ind.trans (rho_X w m hm).symm⟩
  obtain ⟨r,off⟩ := h.represent f rep
  have sh := off.transform w.σ q cop (fun c => ⟨_,rho_sig w m hm c⟩)
    (RatFunc.C ξ) (by rw [move];exact congrArg (· * _) (rho_C w m hm ξ).symm)
  have diff := Off.add (off.scale a) (sh.scale (-1))
  have sub : ρ a * (f - ρ r) + ρ (-1) * w.σ (f - ρ r) = ρ (II106.sig q r - (a*r+b)) := by
    change rho w m hm a * (f - rho w m hm r) + rho w m hm (-1) * w.σ (f - rho w m hm r) = _
    simp only [ρ,map_neg,map_one,map_sub,eq,rho_sig,map_add,map_mul]
    ring
  rw [sub] at diff
  exact ⟨r,sub_eq_zero.mp (h.disjoint _ diff)⟩

end II174
