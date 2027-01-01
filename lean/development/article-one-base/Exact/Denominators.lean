import Exact.Controls

/-! Reduced denominators under substitution. The masked pole produces a
nonzero class even though the unrestricted total sum gives zero. -/
noncomputable section
namespace ArticleI
open Polynomial

theorem polyTranslate {d : ℕ} (hd : 0 < d) (p : K[X]) :
    ((expand K d p : K[X]) : Series) = V d (p : Series) := by
  ext n
  rw [coeff_coe,coeff_expand hd,V,PowerSeries.coeff_mk,coeff_coe]

theorem repTranslate {d : ℕ} (hd : 0 < d) {f : Series} {N D : K[X]}
    (h : Represents f N D) : Represents (V d f) (expand K d N) (expand K d D) := by
  constructor
  · rw [expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X,zero_pow hd.ne']
    exact h.1
  · rw [polyTranslate hd,polyTranslate hd,Vexpand hd.ne',Vexpand hd.ne',Vexpand hd.ne',
      ← map_mul,h.2]

theorem denominatorDivides {f : Series} {N D A B : K[X]}
    (h : Represents f N D) (hc : IsCoprime N D) (g : Represents f A B) : D ∣ B :=
  hc.symm.dvd_of_dvd_mul_left (by rw [crossIdentity h g]; exact dvd_mul_left _ _)

theorem repSubtract {f g : Series} {N D A B : K[X]}
    (h : Represents f N D) (k : Represents g A B) :
    Represents (f-g) (N*B-A*D) (D*B) := by
  refine ⟨by rw [eval_mul]; exact mul_ne_zero h.1 k.1,?_⟩
  rw [coe_mul,coe_sub,coe_mul,coe_mul,← h.2,← k.2]
  ring

theorem forcedDivisibility {f R : Series} {A B N D : K[X]} {d : ℕ} (hd : 0 < d)
    (e : f - V d f = R) (k : Represents R A B)
    (h : Represents f N D) (hc : IsCoprime N D) :
    expand K d D ∣ D * B := by
  have g := repSubtract h k
  rw [show f - R = V d f by rw [← e,sub_sub_cancel]] at g
  have c2 : IsCoprime (expand K d N) (expand K d D) := by
    obtain ⟨a,b,t⟩ := hc
    refine ⟨expand K d a,expand K d b,?_⟩
    rw [← map_mul,← map_mul,← map_add,t,map_one]
  exact denominatorDivides (repTranslate hd h) c2 g

theorem forcedDegreeZero {D : K[X]} (nz : D.eval 0 ≠ 0)
    (dvd : expand K 2 D ∣ D * maskedFactor) : D.natDegree = 0 := by
  obtain ⟨E,e⟩ := dvd
  have nd : D ≠ 0 := by intro h; simp [h] at nz
  have nm : maskedFactor ≠ 0 := by
    intro h
    have := congrArg (eval (0 : K)) h
    simp [maskedFactor] at this
  have n := mul_ne_zero nd nm
  rw [e] at n
  have deg := congrArg natDegree e
  rw [natDegree_mul nd nm,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n),
    natDegree_expand] at deg
  have small : maskedFactor.natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    simp [natDegree_C_mul (by norm_num : (2:K) ≠ 0)]
  by_contra hn
  have de : E.natDegree = 0 := by omega
  have ee : E = 1 := by
    have ex := congrArg (eval (0:K)) e
    rw [eval_mul,eval_mul,expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X,zero_pow (by decide : 2 ≠ 0),
      show eval 0 maskedFactor = 1 by simp [maskedFactor]] at ex
    rw [eq_C_of_natDegree_eq_zero de,coeff_zero_eq_eval_zero,← mul_left_cancel₀ nz ex,map_one]
  rw [ee,mul_one,maskedFactor,mul_sub,mul_one,← mul_assoc,mul_comm D (C 2)] at e
  have a := congrArg (fun p : K[X] => p.coeff 1) e
  have b := congrArg (fun p : K[X] => p.coeff 2) e
  simp only [coeff_sub,coeff_mul_X,coeff_C_mul,coeff_expand (by decide : 0 < 2)] at a b
  norm_num [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < 2)] at a b
  rw [← coeff_zero_eq_eval_zero] at nz
  apply nz
  linear_combination -1/2 * a - 1/6 * b

theorem forcedIrrational {f : Series} (e : f - V 2 f = forbidden) : f ∉ rational := by
  rintro ⟨N,D,h⟩
  obtain ⟨A,B,g,c,_⟩ := reduced h
  have hb := forcedDegreeZero g.1 (forcedDivisibility (by decide : 0 < 2) e forbiddenEq g c)
  have cycl : Cyclotomic B := by
    intro w hw
    rw [eq_C_of_natDegree_eq_zero hb,eval₂_C,coeff_zero_eq_eval_zero] at hw
    exact (g.1 (embed.injective (hw.trans (map_zero embed).symm))).elim
  obtain ⟨E,he,cv⟩ := inverseConverges B g.1 cycl
  have eq : f = (A : Series) * E := by rw [← g.2,mul_comm (B:Series),mul_assoc,he,mul_one]
  have conv : Converges f := eq.symm ▸ convMul (convPoly A) cv
  exact forcedDiverges e (conv _ (by norm_num)).of_norm

theorem maskedCounterexample :
    ∃ f : Series, PowerSeries.constantCoeff f = 0 ∧ f - V 2 f = forbidden ∧
      cl f ≠ 0 ∧ ¬Summable (term f (1/2)) ∧ ∑' n, term f (1/2) n = 0 := by
  obtain ⟨f,h,e,u,v⟩ := falseZero
  exact ⟨f,h,e,fun k => forcedIrrational e ((Submodule.Quotient.mk_eq_zero rational).mp k),u,v⟩
end ArticleI
