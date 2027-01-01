import Core.Descend253
noncomputable section
namespace II254
open II174 II253
variable {k : Type} [Field k] {u q : ℕ}
theorem sig (hq : 0 < q) (f : RatFunc k) : II106.sig q f = sub k hq f := by
  conv_rhs => rw [← RatFunc.num_div_denom f,map_div₀]
  change _ = sub k hq (embed k _) / sub k hq (embed k _)
  rw [sub_emb,sub_emb]
  rfl

def pair (l q : ℕ) (A B D : RatFunc k) :=
  ∃ x y : RatFunc k, II106.sig q x - x = D/A ∧
    II106.sig q y - A^(l-1)*y = B/A*(x-(II106.sig q x)^l)

theorem reduce (hu : 0 < u) (hq : 0 < q) (h : ∃ n : ℕ, u ∣ q^n)
    (l : ℕ) (A B D : RatFunc k) (ha : A ≠ 0)
    (e : pair l q (sub k hu A) (sub k hu B) (sub k hu D)) : pair l q A B D := by
  obtain ⟨x,y,hx,hy⟩ := e
  rw [sig hq] at hx
  rw [sig hq,sig hq] at hy
  obtain ⟨a,rfl⟩ := descend hu hq h x (by
    intro S hs sx
    rw [← sub_sub_cancel (sub k hq x) x,hx]
    exact S.sub_mem sx (S.div_mem (hs ⟨D,rfl⟩) (hs ⟨A,rfl⟩)))
  rw [commute hq hu] at hx hy
  obtain ⟨b,rfl⟩ := descend hu hq h y (by
    intro S hs sy
    have mem (r : RatFunc k) : sub k hu r ∈ S := hs ⟨r,rfl⟩
    have hm := S.sub_mem sy (S.mul_mem (S.div_mem (mem B) (mem A))
      (S.sub_mem (mem a) (S.pow_mem (mem (sub k hq a)) l)))
    rw [← hy,sub_sub_cancel] at hm
    have hn := pow_ne_zero (l-1) ((map_ne_zero_iff (sub k hu) (sub k hu).injective).mpr ha)
    simpa only [mul_div_cancel_left₀ _ hn] using S.div_mem hm (S.pow_mem (mem A) (l-1)))
  rw [commute hq hu] at hy
  refine ⟨a,b,?_,?_⟩
  · apply (sub k hu).injective
    rw [sig hq,map_sub,map_div₀]
    exact hx
  · apply (sub k hu).injective
    simp only [sig hq,map_sub,map_mul,map_pow,map_div₀]
    exact hy

open Polynomial
theorem regular (hu : 0 < u) (f : RatFunc k)
    (hd : (sub k hu f).denom.eval 0 ≠ 0) (hn : (sub k hu f).num.eval 0 = 0) :
    f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 := by
  let z := sub k hu f
  have E : embed k (expand k u f.num) / embed k (expand k u f.denom) =
      embed k z.num / embed k z.denom := by
    rw [← sub_emb hu,← sub_emb hu,← map_div₀]
    exact (congrArg (sub k hu) (RatFunc.num_div_denom f)).trans (RatFunc.num_div_denom z).symm
  have eq := (div_eq_div_iff ((map_ne_zero_iff _ embInj).mpr
    ((expand_ne_zero hu).mpr f.denom_ne_zero)) ((map_ne_zero_iff _ embInj).mpr z.denom_ne_zero)).mp E
  rw [← map_mul,← map_mul] at eq
  have e := congrArg (eval (0:k)) (embInj eq)
  change z.num.eval 0 = 0 at hn
  simp only [eval_mul,hn,zero_mul,expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X,
    zero_pow hu.ne'] at e
  have n := (mul_eq_zero.mp e).resolve_right hd
  refine ⟨fun d => ?_,n⟩
  obtain ⟨P,Q,H⟩ := f.isCoprime_num_denom
  have c := congrArg (eval (0:k)) H
  simp [n,d] at c

theorem affine (hu : 0 < u) (hq : 0 < q) (h : ∃ n : ℕ, u ∣ q^n)
    (l : ℕ) (A B R : RatFunc k) (f : RatFunc k)
    (hd : f.denom.eval 0 ≠ 0) (hn : f.num.eval 0 = 0)
    (e : f - sub k hu A * II106.sig q f - sub k hu B * (II106.sig q f)^l = sub k hu R) :
    ∃ g : RatFunc k, g.denom.eval 0 ≠ 0 ∧ g.num.eval 0 = 0 ∧
      g - A * II106.sig q g - B * (II106.sig q g)^l = R := by
  rw [sig hq] at e
  obtain ⟨g,rfl⟩ := descend hu hq h f (by
    intro S hs sf
    have mem (r : RatFunc k) : sub k hu r ∈ S := hs ⟨r,rfl⟩
    have r := mem R
    rw [← e] at r
    simpa only [sub_add_cancel] using S.add_mem
      (S.add_mem r (S.mul_mem (mem B) (S.pow_mem sf l))) (S.mul_mem (mem A) sf))
  obtain ⟨d,n⟩ := regular hu g hd hn
  refine ⟨g,d,n,(sub k hu).injective ?_⟩
  rw [commute hq hu] at e
  simp only [sig hq,map_sub,map_mul,map_pow]
  exact e
end II254
