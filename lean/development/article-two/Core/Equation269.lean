import Core.Paths268
noncomputable section
namespace II269
open II185 II265 II266 II106 II107 II105 PowerSeries
private theorem polyMem (P : Polynomial ℂ) : inc P.toPowerSeries ∈ base := by
  have hx : inc X ∈ base := IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add,map_add]; exact base.add_mem hp hq
  | monomial i c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
      Polynomial.coe_X,Polynomial.coe_C,map_mul,map_pow]
    apply base.mul_mem _ (base.pow_mem hx i)
    rw [show (C c : PowerSeries ℂ) = algebraMap ℂ (PowerSeries ℂ) c from rfl]
    change algebraMap (PowerSeries ℂ) Fr _ ∈ base
    rw [← IsScalarTower.algebraMap_apply]
    exact base.algebraMap_mem c

variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]
def lift (n : ℕ) (hn : 0 < n) : PowerSeries K →+* Fr :=
  inc.comp ((expand n hn.ne').toRingHom.comp (PowerSeries.map (algebraMap K ℂ)))
theorem poly (n : ℕ) (hn : 0 < n) (p : Polynomial K) : lift n hn p.toPowerSeries ∈ base := by
  change inc (expand n hn.ne' (PowerSeries.map _ _)) ∈ base
  have e : PowerSeries.map (algebraMap K ℂ) p.toPowerSeries =
      (p.map (algebraMap K ℂ)).toPowerSeries := by ext; simp [coeff_map]
  rw [e,II184.expPoly]
  exact polyMem _
theorem nz (n : ℕ) (hn : 0 < n) (p : Polynomial K) (hp : p ≠ 0) :
    lift n hn p.toPowerSeries ≠ 0 := by
  intro e
  have E := II265.inj hn (show inc (expand n hn.ne' (PowerSeries.map (algebraMap K ℂ) p.toPowerSeries)) =
      inc (expand n hn.ne' 0) by rw [map_zero,map_zero]; exact e)
  apply hp
  ext m
  have H := congrArg (coeff m) E
  simpa [coeff_map] using H
variable {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type} (t : Data l q I G)
theorem rational (i : I) (g : G i) (n : ℕ) (hn : 0 < n) :
    lift n hn (input t K i g) ∈ base := by
  let Q := liftP K ((1-Polynomial.X^(t.a i g))^(t.b i g))
  have E : Q.toPowerSeries * input t K i g = (liftP K (t.p i g)).toPowerSeries := by
    rw [input,← mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [show constantCoeff Q.toPowerSeries = 1 from denom t i g];exact one_ne_zero),one_mul]
  have ne : Q ≠ 0 := by
    have H : constantCoeff Q.toPowerSeries = 1 := denom t i g
    intro z; simp [z] at H
  have e := congrArg (lift n hn) E
  rw [map_mul] at e
  rw [← inv_mul_cancel_left₀ (nz n hn Q ne) (lift n hn (input t K i g)),e]
  exact base.mul_mem (base.inv_mem (poly n hn Q)) (poly n hn _)

theorem equation (hq : 2 ≤ q) (i : I) (g : G i) (x : K × K) (f : Germ K)
    (hf : solves t i x g f) (n : ℕ) (hn : 0 < n) :
    atN (scalar f) n = lift n hn (input t K i g) + ∑ d ∈ alphabet t i,
      lift n hn (weight t i x d).toPowerSeries * atN (scalar f) (n*(q*d)) := by
  rw [atN,dite_eq_left hn]
  change lift n hn (hassePair 0 0 f) = _
  rw [pairEq t i x g f hf,map_add,map_sum]
  simp only [and_self,ite_true]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  have pd := letter t i hq d hd
  have h : 0 < q*d := by omega
  simp only [pairBranch,Nat.not_lt_zero,and_false,ite_false,add_zero,II106.subst,
    dite_eq_left h.ne',hasse_expandParameters,map_mul,atN,dite_eq_left (Nat.mul_pos hn h)]
  congr 1
  simp only [lift,RingHom.coe_comp,Function.comp_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,PowerSeries.map_expand,← expand_mul,scalar]
end II269
