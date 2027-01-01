import Core.Divisor176
import Core.Weight174
noncomputable section
namespace II176
open II106 II174 II175 II155 Polynomial
open scoped Classical
variable {k : Type} [Field k] [IsAlgClosed k] {q l : ℕ}
variable (w : Setup k q)
private theorem splitPoly (P : Polynomial k) (pn : P ≠ 0)
    (h : ∀ a : k, a ≠ 0 → ¬P.IsRoot a) :
    II155.i k (II106.rf P) =
      w.world.c P.leadingCoeff * w.world.x ^ P.roots.card := by
  have he : P.roots = Multiset.replicate P.roots.card 0 := by
    apply Multiset.eq_replicate_card.mpr
    intro a ha
    by_contra hn
    exact h a hn ((mem_roots pn).mp ha)
  have e := (IsAlgClosed.splits P).eq_prod_roots
  rw [he,Multiset.map_replicate,Multiset.prod_replicate,map_zero,sub_zero] at e
  conv => lhs; rw [e]
  rw [II106.rf,map_mul,map_mul,map_pow,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
  rfl

private theorem remainder (S : RatFunc k) (sn : S ≠ 0) (h : ∀ y, ord S y = 0) :
    ∃ (c : k) (z : O k), c ≠ 0 ∧ z ≠ 0 ∧ II155.i k S = w.world.c c * z ∧ w.σ z = z^q := by
  have eq (a : k) (ha : a ≠ 0) :
      S.num.rootMultiplicity a = S.denom.rootMultiplicity a := by
    have H := h (Units.mk0 a ha)
    rw [ord,Finsupp.sub_apply,rootsQ_apply,rootsQ_apply,sub_eq_zero] at H
    exact_mod_cast H
  have nn := RatFunc.num_ne_zero sn
  have dn := S.denom_ne_zero
  have nz (a : k) (ha : a ≠ 0) : ¬ S.num.IsRoot a := by
    intro p
    have d := (rootMultiplicity_pos dn).mp ((eq a ha) ▸ (rootMultiplicity_pos nn).mpr p)
    obtain ⟨A,B,e⟩ := S.isCoprime_num_denom
    have E := congrArg (Polynomial.eval a) e
    unfold IsRoot at p d
    simp [p,d] at E
  have dz (a : k) (ha : a ≠ 0) : ¬ S.denom.IsRoot a := by
    rw [← rootMultiplicity_pos dn,← eq a ha,rootMultiplicity_pos nn]
    exact nz a ha
  let c := S.num.leadingCoeff / S.denom.leadingCoeff
  let z := w.world.x^S.num.roots.card / w.world.x^S.denom.roots.card
  have cn : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr nn) (leadingCoeff_ne_zero.mpr dn)
  have E : II155.i k S = w.world.c c * z := by
    conv => lhs; rw [← S.num_div_denom,map_div₀]
    change II155.i k (II106.rf S.num) / II155.i k (II106.rf S.denom) = _
    rw [splitPoly w S.num nn nz,splitPoly w S.denom dn dz]
    unfold c z
    rw [map_div₀,div_mul_div_comm]
  refine ⟨c,z,cn,?_,E,?_⟩
  · intro h
    rw [h,mul_zero] at E
    exact sn ((map_eq_zero_iff _ (II155.i k).injective).mp E)
  · unfold z
    rw [map_div₀,map_pow,map_pow,show w.σ w.world.x = w.world.x^q from w.world.move,
      div_pow,pow_right_comm w.world.x q,pow_right_comm w.world.x q]

private theorem scalarSolution (R r z : O k) (c : k) (n : ℕ) (hn : 0 < n)
    (Rn : R ≠ 0) (rn : r ≠ 0) (zn : z ≠ 0) (cn : c ≠ 0)
    (h : R^n = w.world.c c * z * (w.σ r / r)) (hz : w.σ z = z^q) :
    ∃ f : O k, f ≠ 0 ∧ ∃ γ : k, γ ≠ 0 ∧ w.σ f/f = w.world.c γ * R := by
  let d := q-1
  have hd : 0 < d := by have := w.a.pos; unfold d; omega
  have N := Nat.mul_pos hn hd
  obtain ⟨f,hf⟩ := IsAlgClosed.exists_pow_nat_eq (z * r^d) N
  have fn : f ≠ 0 := by
    intro e
    rw [e,zero_pow N.ne'] at hf
    exact (mul_ne_zero zn (pow_ne_zero _ rn)) hf.symm
  have cn' : w.world.c c ≠ 0 := (map_ne_zero_iff _ w.world.c.injective).mpr cn
  have sr : w.σ r ≠ 0 := (map_ne_zero_iff _ w.σ.injective).mpr rn
  have e : (w.σ f/f/R)^(n*d) = w.world.c ((c⁻¹)^d) := by
    rw [div_pow,div_pow,← map_pow,hf,map_mul,map_pow,hz,pow_mul R,h,map_pow,map_inv₀,
      show z^q = z^(d+1) by congr 1; unfold d; omega,pow_succ z d]
    rw [show z ^ d * z * w.σ r ^ d / (z * r ^ d) = (z * (w.σ r/r))^d by
      rw [mul_pow,div_pow]; field_simp]
    rw [mul_assoc (w.world.c c),mul_pow (w.world.c c),inv_pow]
    have np := pow_ne_zero d (mul_ne_zero zn (div_ne_zero sr rn))
    field_simp
  obtain ⟨γ,hγ⟩ := II174.Orbit.scalarPow (C:=k) (y:=w.σ f/f/R) N ⟨_,e.symm⟩
  have sr' : w.σ f ≠ 0 := (map_ne_zero_iff _ w.σ.injective).mpr fn
  refine ⟨f,fn,γ,?_,(div_eq_iff Rn).mp hγ.symm⟩
  intro g
  rw [g,map_zero] at hγ
  exact (div_ne_zero (div_ne_zero sr' fn) Rn) hγ.symm

theorem converse [hp : Fact l.Prime] [CharP k l] (cop : Nat.Coprime q l)
    (R : RatFunc k) (rn : R ≠ 0) (h : cob q (fun y : kˣ => ord R y)) :
    ∃ f : O k, f ≠ 0 ∧ ∃ γ : k, γ ≠ 0 ∧ w.σ f/f = w.world.c γ * II155.i k R := by
  obtain ⟨u,hu⟩ := h
  dsimp only at hu
  obtain ⟨r,n,nr,hn,e⟩ := realize u
  have hq : 0 < q := by have := w.a.pos; omega
  have qn : (q:k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  have ns : sig q r ≠ 0 := by
    rw [sigEq hq]; exact (map_ne_zero_iff _ (II174.sub k hq).injective).mpr nr
  have nd := div_ne_zero ns nr
  let S := R^n / (sig q r/r)
  have no (x : kˣ) : ord S x = 0 := by
    unfold S
    rw [ordDiv (pow_ne_zero _ rn) nd,ord_pow R rn,ordDiv ns nr,
      ordSig hq qn,hu x,e,e,mul_sub,sub_self]
  obtain ⟨c,z,cn,zn,H,hz⟩ := remainder w S (div_ne_zero (pow_ne_zero _ rn) nd) no
  unfold S at H
  rw [map_div₀,map_pow,map_div₀,sigEq hq,← II174.sub_comm w hq,
    div_eq_iff (by rw [II174.sub_comm w hq,← sigEq hq,← map_div₀]; exact
      (map_ne_zero_iff _ (II155.i k).injective).mpr nd)] at H
  exact scalarSolution w _ _ z c n hn ((map_ne_zero_iff _ (II155.i k).injective).mpr rn)
    ((map_ne_zero_iff _ (II155.i k).injective).mpr nr) zn cn H hz
end II176
