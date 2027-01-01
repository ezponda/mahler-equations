import Core.Return182
noncomputable section
namespace II183
open II105 II106 II107 Polynomial
variable {K : Type} [Field K]

def reg (α : K) : Subalgebra K (PowerSeries K × K) where
  carrier := {f | ∃ P Q : Polynomial K, Q.eval 0 ≠ 0 ∧ Q.eval α ≠ 0 ∧
    Q.toPowerSeries * f.1 = P.toPowerSeries ∧ Q.eval α * f.2 = P.eval α}
  add_mem' := by
    rintro f g ⟨P,Q,h0,hα,e,d⟩ ⟨R,S,k0,kα,u,v⟩
    refine ⟨P*S+Q*R,Q*S,by simpa using mul_ne_zero h0 k0,
      by simpa using mul_ne_zero hα kα,?_,?_⟩
    · simp only [Prod.fst_add,coe_add,coe_mul,← e,← u]; ring
    · simp only [Prod.snd_add,eval_add,eval_mul,← d,← v]; ring
  mul_mem' := by
    rintro f g ⟨P,Q,h0,hα,e,d⟩ ⟨R,S,k0,kα,u,v⟩
    refine ⟨P*R,Q*S,by simpa using mul_ne_zero h0 k0,
      by simpa using mul_ne_zero hα kα,?_,?_⟩
    · simp only [Prod.fst_mul,coe_mul,← e,← u]; ring
    · simp only [Prod.snd_mul,eval_mul,← d,← v]; ring
  algebraMap_mem' := by
    intro x
    refine ⟨C x,1,by simp,by simp,?_,?_⟩
    · change (1 : Polynomial K).toPowerSeries * PowerSeries.C x = _
      simp
    · change (1 : Polynomial K).eval α * x = _
      simp

def sp (α : K) : reg α →ₐ[K] K :=
  (AlgHom.snd K (PowerSeries K) K).comp (reg α).val
def germ (α : K) : reg α →ₐ[K] PowerSeries K :=
  (AlgHom.fst K (PowerSeries K) K).comp (reg α).val

private theorem dilate (p : Polynomial K) (n : ℕ) (hn : 0 < n) :
    PowerSeries.expand n hn.ne' p.toPowerSeries = (p.comp (X^n)).toPowerSeries := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp,coe_add,map_add,hp,hq]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [mul_comp,pow_comp,PowerSeries.expand_C]

theorem polyReg (p : Polynomial K) (n : ℕ) (hn : 0 < n) (α : K) :
    (PowerSeries.expand n hn.ne' p.toPowerSeries, p.eval (α^n)) ∈ reg α := by
  refine ⟨p.comp (X^n),1,by simp,by simp,?_,?_⟩
  · simp [dilate p n hn]
  · simp [eval_comp]

variable [CharZero K] {Ω : Type} [NormedField Ω] [Algebra K Ω]
    {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type}
theorem jetReg (t : Data l q I G) (i : I) (g : G i) (j n : ℕ) (hn : 0 < n)
    (α : K) (hz : ‖algebraMap K Ω α‖ < 1) :
    let pair := diff^[j] (liftP K (t.p i g), (1-Polynomial.X^(t.a i g))^(t.b i g))
    (PowerSeries.expand n hn.ne' (theta^[j] (input t K i g)),
      pair.1.eval (α^n) / pair.2.eval (α^n)) ∈ reg α := by
  let p := (liftP K (t.p i g), (1-Polynomial.X^(t.a i g) : Polynomial K)^(t.b i g))
  have hd (x : K) (hx : ‖algebraMap K Ω x‖ < 1) : (diff^[j] p).2.eval x ≠ 0 := by
    induction j with
    | zero =>
      have ha := ((t.ok i).2.2.2.2 g).2.2.1
      have ne : x^(t.a i g) ≠ 1 := by
        intro he
        have lt := pow_lt_one₀ (norm_nonneg _) hx ha.ne'
        rw [← norm_pow,← map_pow,he,map_one,norm_one] at lt
        exact lt.false
      simpa [p] using pow_ne_zero (t.b i g) (sub_ne_zero.mpr (Ne.symm ne))
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simpa [diff] using pow_ne_zero 2 ih
  have he : input t K i g * p.2.toPowerSeries = p.1.toPowerSeries := by
    have dc := denom (K := K) t i g
    have ec : liftP K ((1-Polynomial.X^(t.a i g))^(t.b i g)) = p.2 := by simp [p,liftP]
    rw [ec] at dc
    rw [input,ec,mul_comm,← mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [dc];exact one_ne_zero),one_mul]
  have hα := hd (α^n) (by rw [map_pow,norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hn.ne')
  refine ⟨(diff^[j] p).1.comp (X^n),(diff^[j] p).2.comp (X^n),?_,?_,?_,?_⟩
  · simpa [eval_comp,hn.ne'] using hd 0 (by simp)
  · simpa [eval_comp] using hα
  · rw [← dilate _ n hn,← dilate _ n hn,mul_comm,← map_mul,II181.thetaRatio p _ he]
  · simp only [eval_comp,eval_pow,eval_X]
    exact mul_div_cancel₀ _ hα
end II183
