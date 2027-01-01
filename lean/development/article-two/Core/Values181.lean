import Core.Eval181
noncomputable section
namespace II181
open II107 (input euler denom)
open PowerSeries II105 II106
variable {K : Type} [Field K] {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
def atVal (z : Ω) (f : PowerSeries K) (a : Ω) := conv z f ∧ ev z f = a
variable {z a b : Ω} {f g : PowerSeries K}
theorem atVal.add (h : atVal z f a) (k : atVal z g b) : atVal z (f+g) (a+b) := by
  have e : term z (f+g) = fun n => term z f n + term z g n := by funext; simp [term,add_mul]
  constructor
  · rw [conv,e]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (h.1.add k.1)
  · rw [ev,e,h.1.of_norm.tsum_add k.1.of_norm,← h.2,← k.2]; rfl
theorem atVal.mul (h : atVal z f a) (k : atVal z g b) : atVal z (f*g) (a*b) :=
  ⟨h.1.mul k.1,by rw [ev_mul h.1 k.1,h.2,k.2]⟩
omit [CompleteSpace Ω] in
theorem atVal.zero : atVal z (0 : PowerSeries K) 0 := by simp [atVal,conv,ev,term]
theorem atVal.sum {ι : Type} (s : Finset ι) (f : ι → PowerSeries K) (a : ι → Ω)
    (h : ∀ i ∈ s, atVal z (f i) (a i)) : atVal z (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (atVal.zero (K := K) (z := z))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
omit [CompleteSpace Ω] in
theorem atVal.expandAt (d : ℕ) (hd : d ≠ 0) (h : atVal (z^d) f a) :
    atVal z (expand d hd f) a := by
  have inj : Function.Injective (fun n => d*n) := fun _ _ e => Nat.eq_of_mul_eq_mul_left (by omega) e
  have off : ∀ n ∉ Set.range (fun n => d*n), term z (expand d hd f) n = 0 := by
    intro n hn
    have nd : ¬d ∣ n := fun ⟨k,hk⟩ => hn ⟨k,hk.symm⟩
    simp [term,coeff_expand_of_not_dvd d hd f nd]
  constructor
  · apply (inj.summable_iff (f := fun n => ‖term z (expand d hd f) n‖)
      (fun n hn => by rw [off n hn,norm_zero])).mp
    simpa [Function.comp_def,term,pow_mul,conv] using h.1
  · rw [ev,← inj.tsum_eq (f := term z (expand d hd f)) (fun n hn => by
      by_contra he; exact hn (off n he))]
    simpa [ev,term,pow_mul] using h.2
omit [CompleteSpace Ω] in
theorem atVal.poly (x : K) (p : Polynomial K) :
    atVal (algebraMap K Ω x) p.toPowerSeries (algebraMap K Ω (p.eval x)) := by
  refine ⟨conv.poly _,?_⟩
  rw [ev,tsum_eq_sum (s := p.support),Polynomial.eval_eq_sum,Polynomial.sum_def,map_sum]
  · simp [term,Polynomial.coeff_coe]
  · intro n hn
    simp [term,Polynomial.coeff_coe,Polynomial.notMem_support_iff.mp hn]
variable [CharZero K]
theorem thetaPoly (p : Polynomial K) : theta p.toPowerSeries = (euler p).toPowerSeries := by
  ext n
  cases n with
  | zero => simp [coeff_theta,euler,Polynomial.coeff_coe]
  | succ n =>
    rw [coeff_theta,Polynomial.coeff_coe,Polynomial.coeff_coe,euler,Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative,mul_comm,Nat.cast_add,Nat.cast_one]
omit [CompleteSpace Ω] in
theorem atVal.jetPoly (x : K) (p : Polynomial K) (j : ℕ) :
    atVal (algebraMap K Ω x) (theta^[j] p.toPowerSeries) (algebraMap K Ω ((euler^[j] p).eval x)) := by
  have e : theta^[j] p.toPowerSeries = (euler^[j] p).toPowerSeries := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,thetaPoly]
  rw [e]; exact atVal.poly _ _

theorem thetaRatio (p : Polynomial K × Polynomial K) (f : PowerSeries K)
    (h : f * p.2.toPowerSeries = p.1.toPowerSeries) (j : ℕ) :
    theta^[j] f * (diff^[j] p).2.toPowerSeries = (diff^[j] p).1.toPowerSeries := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have e := congrArg theta ih
    rw [theta_leibniz,thetaPoly,thetaPoly] at e
    let u := diff^[j] p
    have eq : (diff u).1 = euler u.1 * u.2 - u.1 * euler u.2 := by simp [diff,euler]; ring
    change theta (theta^[j] f) * (u.2^2).toPowerSeries = (diff u).1.toPowerSeries
    rw [eq,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_pow]
    unfold u
    rw [← e,← ih]
    ring

variable {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type} (t : Data l q I G)
theorem atInput (i : I) (g : G i) (x : K) (hz : ‖algebraMap K Ω x‖ < 1) (j : ℕ) :
    let pair := diff^[j] (liftP K (t.p i g), (1-Polynomial.X^(t.a i g))^(t.b i g))
    atVal (algebraMap K Ω x) (theta^[j] (input t K i g))
      (algebraMap K Ω (pair.1.eval x / pair.2.eval x)) := by
  let p := (liftP K (t.p i g), (1-Polynomial.X^(t.a i g) : Polynomial K)^(t.b i g))
  have hd : (diff^[j] p).2.eval x ≠ 0 := by
    induction j with
    | zero =>
      have ha := ((t.ok i).2.2.2.2 g).2.2.1
      have ne : x^(t.a i g) ≠ 1 := by
        intro he
        have lt := pow_lt_one₀ (norm_nonneg _) hz ha.ne'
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
  have cv : conv (algebraMap K Ω x) (theta^[j] (input t K i g)) := by
    obtain ⟨R,hr,hr'⟩ := exists_between hz
    have rp := lt_of_le_of_lt (norm_nonneg _) hr
    have h := inputRadius (Ω := Ω) (K := K) t i g rp.le hr'
    apply jetSum hr j
    exact ⟨∑' n, major Ω R (input t K i g) n,
      fun n => h.le_tsum n (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg rp.le i))⟩
  refine ⟨cv,?_⟩
  have e := ev_mul cv (conv.poly (diff^[j] p).2)
  rw [thetaRatio p _ he,(atVal.poly x _).2,(atVal.poly x _).2] at e
  rw [map_div₀]
  exact (eq_div_iff (map_ne_zero_iff _ (algebraMap K Ω).injective |>.mpr hd)).mpr e.symm
section
omit [CharZero K]
theorem thetaAdd (j : ℕ) (f g : PowerSeries K) :
    theta^[j] (f+g) = theta^[j] f + theta^[j] g := by
  ext n
  simp [coeff_theta_iterate,mul_add]
theorem thetaSum {I : Type} (j : ℕ) (A : Finset I) (f : I → PowerSeries K) :
    theta^[j] (∑ i ∈ A, f i) = ∑ i ∈ A, theta^[j] (f i) := by
  ext n
  simp [coeff_theta_iterate, Finset.mul_sum]
@[simp] theorem thetaZero (j : ℕ) : theta^[j] (0 : PowerSeries K) = 0 := by
  ext n
  simp [coeff_theta_iterate]
omit [CompleteSpace Ω] in
theorem valC (z : Ω) (a : K) : atVal z (C a) (algebraMap K Ω a) := by
  have eq : term z (C a) = fun n => if n = 0 then algebraMap K Ω a else 0 := by
    funext n
    by_cases h : n = 0 <;> simp [term,coeff_C,h]
  simp [atVal,conv,ev,eq,apply_ite]
  apply summable_of_ne_finset_zero (s := {0})
  simp; tauto

end
theorem valProduct (x : K) (p : Polynomial K) (j d : ℕ) (hd : d ≠ 0)
    (F : PowerSeries K) (u : ℕ → Ω)
    (hu : ∀ i, atVal ((algebraMap K Ω x)^d) (theta^[i] F) (u i)) :
    atVal (algebraMap K Ω x) (theta^[j] (p.toPowerSeries * expand d hd F))
      (∑ i ∈ Finset.range (j+1), algebraMap K Ω
        ((j.choose i:K) * (d:K)^i * (euler^[j-i] p).eval x) * u i) := by
  rw [theta_iterate_mul]
  apply atVal.sum
  intro i _
  rw [theta_iterate_expand]
  have h := (valC (algebraMap K Ω x) (j.choose i:K)).mul
    ((atVal.jetPoly x p (j-i)).mul ((valC _ ((d:K)^i)).mul (atVal.expandAt d hd (hu i))))
  convert h using 1
  simp only [map_mul]
  ring

end II181
