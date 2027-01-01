import Core.OneNorm174
import Mathlib.Algebra.Polynomial.FieldDivision
noncomputable section
namespace II174
open Polynomial
variable {k : Type} [Field k]

theorem root_pow (p : Polynomial k) (pn : p ≠ 0) (x : k) (r : ℕ) :
    (p^r).rootMultiplicity x = r * p.rootMultiplicity x := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ pn) pn),ih,Nat.succ_mul]

theorem root_expand (p : Polynomial k) (pn : p ≠ 0) (x : k) (hx : x ≠ 0)
    (n : ℕ) (hn : (n:k) ≠ 0) :
    (expand k n p).rootMultiplicity x = p.rootMultiplicity (x^n) := by
  have pos : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at hn)
  let A := X^n - C (x^n)
  have dn : ¬ (derivative A).IsRoot x := by
    unfold A
    rw [derivative_sub,derivative_C,sub_zero,derivative_X_pow,IsRoot,eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero hn (pow_ne_zero _ hx)
  have an : A ≠ 0 := by intro h; simp [h] at dn
  have ra : A.rootMultiplicity x = 1 := by
    have ap : 0 < A.rootMultiplicity x := (rootMultiplicity_pos an).mpr (by simp [IsRoot,A])
    by_contra he
    have u := isRoot_iterate_derivative_of_lt_rootMultiplicity
      (show 1 < A.rootMultiplicity x by omega)
    exact dn u
  obtain ⟨g,hg,h⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd pn (x^n)
  have nz : expand k n p ≠ 0 := (expand_ne_zero pos).mpr pn
  have eg : expand k n p = A^(p.rootMultiplicity (x^n)) * expand k n g := by
    conv => lhs; rw [hg,map_mul,map_pow,map_sub,expand_X,expand_C]
  have z : ¬ (expand k n g).IsRoot x := by
    rw [expand_eq_comp_X_pow,isRoot_comp,eval_pow,eval_X]
    exact (mt dvd_iff_isRoot.mpr h)
  rw [eg] at nz ⊢
  rw [rootMultiplicity_mul nz,root_pow _ an,ra,rootMultiplicity_eq_zero z,mul_one,add_zero]

def rootsQ (p : Polynomial k) : kˣ →₀ ℚ :=
  Finsupp.ofSupportFinite (fun y : kˣ => (p.rootMultiplicity (y:k) : ℚ)) (by
    classical
    apply (p.roots.toFinset.finite_toSet.preimage
      (show Set.InjOn (fun y : kˣ => (y:k)) _ from Units.val_injective.injOn)).subset
    intro y hy
    change (p.rootMultiplicity (y:k) : ℚ) ≠ 0 at hy
    have nz : p ≠ 0 := by intro h; simp [h] at hy
    exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr
      ((rootMultiplicity_pos nz).mp (Nat.pos_of_ne_zero (by exact_mod_cast hy)))))

theorem rootsQ_apply (p : Polynomial k) (y : kˣ) :
    rootsQ p y = (p.rootMultiplicity (y:k) : ℚ) := rfl
def ord (z : RatFunc k) : kˣ →₀ ℚ := rootsQ z.num - rootsQ z.denom

theorem ord_frac (a b : Polynomial k) (an : a ≠ 0) (bn : b ≠ 0) (y : kˣ) :
    ord (embed k a / embed k b) y =
      (a.rootMultiplicity (y:k) : ℚ) - b.rootMultiplicity (y:k) := by
  let z := embed k a / embed k b
  have en (p : Polynomial k) (pn : p ≠ 0) := (map_ne_zero_iff (embed k) embInj).mpr pn
  have zn : z ≠ 0 := div_ne_zero (en a an) (en b bn)
  have ex : z.num*b = a*z.denom := by
    apply embInj
    rw [map_mul,map_mul]
    exact (div_eq_div_iff (en _ z.denom_ne_zero) (en _ bn)).mp (RatFunc.num_div_denom z)
  have e := congrArg (rootMultiplicity (y:k)) ex
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero zn) bn),
    rootMultiplicity_mul (mul_ne_zero an z.denom_ne_zero)] at e
  change ord z y = _
  rw [ord,Finsupp.sub_apply,rootsQ_apply,rootsQ_apply,sub_eq_sub_iff_add_eq_add]
  exact_mod_cast e

theorem ord_mul (a b : RatFunc k) (an : a ≠ 0) (bn : b ≠ 0) (y : kˣ) :
    ord (a*b) y = ord a y + ord b y := by
  have e (z : RatFunc k) : embed k z.num / embed k z.denom = z := RatFunc.num_div_denom z
  conv => lhs; rw [← e a,← e b,div_mul_div_comm,← map_mul,← map_mul]
  have n := mul_ne_zero (RatFunc.num_ne_zero an) (RatFunc.num_ne_zero bn)
  have d := mul_ne_zero a.denom_ne_zero b.denom_ne_zero
  rw [ord_frac _ _ n d,rootMultiplicity_mul n,rootMultiplicity_mul d]
  simp only [ord,Finsupp.sub_apply,rootsQ_apply,Nat.cast_add]
  ring

theorem ord_sub {q : ℕ} (hq : 0 < q) (qn : (q:k) ≠ 0) (z : RatFunc k) (zn : z ≠ 0) (y : kˣ) :
    ord (sub k hq z) y = ord z (y^q) := by
  have e : embed k z.num / embed k z.denom = z := RatFunc.num_div_denom z
  conv => lhs; rw [← e,map_div₀,sub_emb,sub_emb]
  rw [ord_frac _ _ ((expand_ne_zero hq).mpr (RatFunc.num_ne_zero zn))
    ((expand_ne_zero hq).mpr z.denom_ne_zero),
    root_expand _ (RatFunc.num_ne_zero zn) _ y.ne_zero q qn,
    root_expand _ z.denom_ne_zero _ y.ne_zero q qn]
  simp only [ord,Finsupp.sub_apply,rootsQ_apply,Units.val_pow_eq_pow_val]

theorem ord_pow (z : RatFunc k) (zn : z ≠ 0) (y : kˣ) (N : ℕ) :
    ord (z^N) y = N * ord z y := by
  have e : embed k z.num / embed k z.denom = z := RatFunc.num_div_denom z
  conv => lhs; rw [← e,div_pow,← map_pow,← map_pow]
  rw [ord_frac _ _ (pow_ne_zero _ (RatFunc.num_ne_zero zn)) (pow_ne_zero _ z.denom_ne_zero),
    root_pow _ (RatFunc.num_ne_zero zn),root_pow _ z.denom_ne_zero]
  simp only [ord,Finsupp.sub_apply,rootsQ_apply,Nat.cast_mul,mul_sub]
end II174
