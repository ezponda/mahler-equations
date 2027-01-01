import Core.Link111
noncomputable section
namespace II112
open MvPolynomial II105 II109 II111
open scoped Classical NumberField
variable {E I : Type} [Field E] [NumberField E] (F : PowerSeries E) (Z : I → PowerSeries E)
def wt (m : Option I →₀ ℕ) := m.sum fun i e => if i.isSome then e else 0
def factor (y : PowerSeries E) := y = F ∨ ∃ i, y = F * Z i
theorem single (m : Option I →₀ ℕ) (d : ℕ) (le : wt m ≤ d) (a : E) :
    ∃ f : Fin d → PowerSeries E, (∀ j, factor F Z (f j)) ∧
      F^d * germ Z (monomial m a) =
      PowerSeries.C a * (PowerSeries.X ^ (m none) * ∏ j, f j) := by
  induction m using Finsupp.induction₂ generalizing d with
  | zero =>
    refine ⟨fun _ => F,fun _ => Or.inl rfl,?_⟩
    simp [germ,PowerSeries.algebraMap_eq];ring
  | add_single i b m _ _ ih =>
    cases i with
    | none =>
      have e : wt (m+Finsupp.single none b) = wt m := by
        unfold wt
        rw [Finsupp.sum_add_index' (by simp) (by intro i u v;cases i <;> simp),
          Finsupp.sum_single_index (by simp)]
        simp
      obtain ⟨f,h,u⟩ := ih d (e ▸ le)
      refine ⟨f,h,?_⟩
      unfold germ at *
      rw [monomial_add_single,map_mul,map_pow,aeval_X,← mul_assoc,u]
      simp only [Option.elim_none,Finsupp.add_apply,Finsupp.single_eq_same,pow_add];ring
    | some i =>
      clear * - le ih
      induction b generalizing d with
      | zero => simp at le ⊢;exact ih _ le
      | succ b hb =>
        have e : m + Finsupp.single (some i) (b+1) =
            (m+Finsupp.single (some i) b)+Finsupp.single (some i) 1 := by rw [Finsupp.single_add,add_assoc]
        rw [e] at le ⊢
        have u : ∀ s : Option I →₀ ℕ, wt (s + Finsupp.single (some i) 1) = wt s + 1 := by
          intro s;unfold wt
          rw [Finsupp.sum_add_index' (by simp) (by intro i u v;cases i <;> simp),
            Finsupp.sum_single_index (by simp)];simp
        rw [u] at le
        cases d with
        | zero => omega
        | succ d =>
          obtain ⟨f,h,g⟩ := hb d (by omega)
          refine ⟨Fin.cons (F*Z i) f,?_,?_⟩
          · intro j;cases j using Fin.cases with
            | zero => exact Or.inr ⟨i,rfl⟩
            | succ j => simpa using h j
          · unfold germ at g ⊢
            rw [monomial_add_single,pow_one,map_mul,aeval_X,pow_succ',Fin.prod_univ_succ]
            simp only [Fin.cons_zero,Fin.cons_succ,Option.elim_some,Finsupp.add_apply,
              Finsupp.single_eq_of_ne (show none ≠ some i by simp),add_zero]
            rw [mul_assoc F,← mul_assoc (F^d),g];simp;ring
theorem expandAux (Q : MvPolynomial (Option I) E) (d : ℕ)
    (deg : ∀ m ∈ Q.support, wt m ≤ d) (z : (Option I →₀ ℕ) → ℤ)
    (hz : ∀ m ∈ Q.support, Q.coeff m = (z m : E)) :
    ∃ f : (Option I →₀ ℕ) → Fin d → PowerSeries E,
      (∀ m ∈ Q.support, ∀ j, factor F Z (f m j)) ∧
      F^d * germ Z Q = aux Q.support z (fun m => m none) f := by
  choose! f h e using fun m hm => single F Z m d (deg m hm) (Q.coeff m)
  refine ⟨f,h,?_⟩
  conv_lhs => rhs; arg 2; rw [Q.as_sum]
  unfold germ aux
  rw [map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  exact (e m hm).trans (by rw [hz m hm])

theorem first (h : PowerSeries.constantCoeff F = 1) (d : ℕ) (Y : PowerSeries E)
    (B : ℝ) (hy : finiteOrderLE Y B) :
    ∃ w : ℕ, Real.log (2+w) ≤ B ∧ PowerSeries.coeff w (F^d * Y) ≠ 0 ∧
      ∀ i < w, PowerSeries.coeff i (F^d * Y) = 0 := by
  obtain ⟨n,hn,le⟩ := hy
  have nz : Y ≠ 0 := fun e => hn (by rw [e,map_zero])
  have u := PowerSeries.order_le n hn
  have v := PowerSeries.order_le 0 (φ:=F^d) (by
    simp [PowerSeries.coeff_zero_eq_constantCoeff,h])
  have o : (F^d * Y).order = Y.order := by
    rw [PowerSeries.order_mul,show (F^d).order = 0 from le_bot_iff.mp v,zero_add]
  have finite : Y.order ≠ ⊤ := by exact ne_top_of_le_ne_top (by simp) u
  have l : Y.order.toNat ≤ n := by exact_mod_cast (ENat.toNat_le_toNat u (by simp))
  refine ⟨Y.order.toNat,(Real.log_le_log (by positivity) (by gcongr)).trans le,?_,?_⟩
  · have t : F^d * Y ≠ 0 := by
      intro e
      apply finite
      rw [← o,e,PowerSeries.order_zero]
    simpa only [o] using PowerSeries.coeff_order t
  · intro i hi
    apply PowerSeries.coeff_mul_of_lt_order
    exact (show (i:ℕ∞) < Y.order.toNat from by exact_mod_cast hi).trans_eq (ENat.natCast_toNat finite)
open Real PowerSeries
def budget (e S c : ℝ) (a d : ℕ) (H : ℝ) :=
  S + d*c*H + d*c + e*(d*(c*H+1)*log a) + (e-1)*(S+d*c*H)
set_option maxHeartbeats 800000 in
theorem exclude (σ : E →+* ℂ) (α : E) (G d : ℕ) (Q : MvPolynomial (Option I) E)
    (W : MvPolynomial I (𝓞 E)) (a : ℕ) (c ρ κ S H : ℝ)
    (hf : constantCoeff F = 1) (ha : 1 ≤ a) (hc : 0 ≤ c) (hr : 0 ≤ ρ) (hs : 0 ≤ S)
    (hz : ∀ i, Summable (fun n => σ (coeff n (Z i)) * (σ α ^ G)^n))
    (hf' : Summable (fun n => σ (coeff n F) * (σ α ^ G)^n))
    (tr : ∀ Y, factor F Z Y → ∀ T : ℕ, Tr T (a^⌈c*log (T+2:ℝ)⌉₊) ((T+2:ℝ)^c) Y)
    (hw : eval₂ (σ.comp (algebraMap (𝓞 E) E)) (fun i => sumValue σ (σ α ^ G) (Z i)) W = 0)
    (div : MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize (α^G) Q)
    (deg : ∀ m ∈ Q.support, wt m ≤ d)
    (short : ∀ m ∈ Q.support, ∃ z : ℤ, Q.coeff m = (z:E) ∧ |(z:ℝ)| ≤ exp (ρ*G))
    (size : (Q.support.card:ℝ) ≤ exp S)
    (contact : finiteOrderLE (germ Z Q) H)
    (hx : ‖σ α ^ G‖ = exp (-κ*G))
    (margin : 3*budget (Module.finrank ℚ E) S c a d H + log 2 <
      (κ-(Module.finrank ℚ E:ℝ)*ρ)*G) : False := by
  choose! z he hbound using short
  obtain ⟨f,good,eq⟩ := expandAux F Z Q d deg z he
  obtain ⟨w,hwlog,hw0,before⟩ := first F hf d _ _ contact
  have v := vanishes σ α G d Z F Q W hf' hz hw div
  rw [eq] at hw0 before v
  let e : ℝ := Module.finrank ℚ E
  let D : ℝ := d*(c*H+1)*log a
  have ep : 1 ≤ e := by unfold e;exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos)
  have p := log_nonneg (show (1:ℝ) ≤ w+2 by linarith [Nat.cast_nonneg (α:=ℝ) w])
  rw [add_comm] at hwlog
  have hp := p.trans hwlog
  have la := log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast ha)
  have dp : 0 ≤ D := by unfold D;positivity
  have ed : 0 ≤ e*D := mul_nonneg (by linarith) dp
  have dc : 0 ≤ (d:ℝ)*c := by positivity
  have t := mul_le_mul_of_nonneg_left hwlog dc
  have b : 0 ≤ S+d*c*H := by positivity
  have u := mul_nonneg (sub_nonneg.mpr ep) b
  have l := mul_le_mul_of_nonneg_left (add_le_add_right t S) (sub_nonneg.mpr ep)
  have ap : 0 < a := ha
  have hd : ((a ^ ⌈c*log (w+2:ℝ)⌉₊:ℕ):ℝ)^d ≤ exp D := by
    rw [Nat.cast_pow,← exp_log (show (0:ℝ) < a by positivity),← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    unfold D
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((Nat.ceil_lt_add_one (show 0 ≤ c*log (w+2:ℝ) by positivity)).le.trans
        (by gcongr)) (by positivity)) la
  change 3*budget e S c a d H + log 2 < _ at margin
  have be : budget e S c a d H = S+d*c*H+d*c+e*D+(e-1)*(S+d*c*H) := rfl
  refine gap Q.support z (fun m => m none) f σ (σ α ^ G) w
    (fun T => a^⌈c*log (T+2:ℝ)⌉₊) ρ κ G _ D S c hr (by positivity) hc hbound size
    (fun T i hi j => tr _ (good i hi j) T) hw0 before (pow_pos ap _) hd
    ?_ ?_ ?_ margin hx v
  · rw [be];linarith
  · rw [be];linarith
  · rw [be];unfold e at *;linarith
