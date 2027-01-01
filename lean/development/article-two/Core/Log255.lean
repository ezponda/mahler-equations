import Core.Pair254
noncomputable section
namespace II255
open II174 II253 II254 Polynomial
variable {k : Type} [Field k] {u q l : ℕ}
def logD (A : Polynomial k) := embed k (X * derivative A) / embed k A
theorem chain (hu : 0 < u) (A : Polynomial k) :
    logD (expand k u A) = u * sub k hu (logD A) := by
  have E : X * derivative (expand k u A) =
      (u : Polynomial k) * expand k u (X * derivative A) := by
    rw [derivative_expand,map_mul,expand_X]
    conv_rhs => arg 2; arg 1; rw [← Nat.sub_add_cancel hu,pow_succ]
    ring
  unfold logD
  rw [map_div₀,sub_emb,sub_emb,E,map_mul,map_natCast,mul_div_assoc]

theorem reduceLog [Fact l.Prime] [CharP (RatFunc k) l]
    (hu : 0 < u) (hq : 0 < q) (h : ∃ n : ℕ, u ∣ q^n)
    (hc : Nat.Coprime u l) (A : Polynomial k) (n : Fin l) (f : RatFunc k)
    (e : q * II106.sig q f - f = logD (expand k u A) + n.val) :
    ∃ (m : Fin l) (g : RatFunc k), q * II106.sig q g - g = logD A + m.val := by
  rw [chain hu,sig hq] at e
  obtain ⟨a,rfl⟩ := descend hu hq h f (by
    intro S hs sf
    rw [← sub_sub_cancel ((q : RatFunc k) * sub k hq f) f,e]
    exact S.sub_mem (S.mul_mem (natCast_mem S q) sf)
      (S.add_mem (S.mul_mem (natCast_mem S u) (hs ⟨_,rfl⟩)) (natCast_mem S _)))
  rw [commute hq hu] at e
  have E : q * sub k hq a - a = u * logD A + n.val := by
    apply (sub k hu).injective
    simp only [map_sub,map_mul,map_natCast,map_add]
    exact e
  let z := (n.val : ZMod l) / u
  have un : (u : ZMod l) ≠ 0 := (ZMod.unitOfCoprime u hc).isUnit.ne_zero
  have hn : (u : RatFunc k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (RatFunc k) l]
    exact fun d => un ((ZMod.natCast_eq_zero_iff u l).mpr d)
  have eq : u * z.val ≡ n.val [MOD l] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
    exact mul_div_cancel₀ _ un
  have eq' := CharP.natCast_eq_natCast' (RatFunc k) l eq
  rw [Nat.cast_mul] at eq'
  refine ⟨⟨z.val,ZMod.val_lt z⟩,a/u,?_⟩
  rw [sig hq,map_div₀,map_natCast,← mul_div_assoc,← sub_div,E,← eq']
  exact (div_eq_iff hn).mpr (by ring)
end II255
