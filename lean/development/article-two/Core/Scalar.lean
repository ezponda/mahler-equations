import Core.Field
import Mathlib.RingTheory.Algebraic.Integral
noncomputable section
namespace II108
open PowerSeries Finset
variable {E : Type} [Field E] [NumberField E]
def bounded (M D : ℕ) (x : E) :=
  (∀ τ : E →+* ℂ, ‖τ x‖ ≤ (M:ℝ)) ∧ IsIntegral ℤ ((D:E)*x)
variable {M D A B : ℕ} {x y : E}
theorem bounded.zero : bounded M D (0:E) := by
  simp [bounded];exact isIntegral_zero
theorem bounded.one : bounded 1 1 (1:E) := by simp [bounded];exact isIntegral_one
theorem bounded.mono (h : bounded M D x) (le : M ≤ A) (dv : D ∣ B) : bounded A B x := by
  obtain ⟨c,rfl⟩ := dv
  refine ⟨fun τ => (h.1 τ).trans (by exact_mod_cast le),?_⟩
  rw [Nat.cast_mul,mul_comm (D:E),mul_assoc]
  exact (isIntegral_natCast (R := ℤ) c).mul h.2
theorem bounded.mul (h : bounded M D x) (k : bounded A B y) : bounded (M*A) (D*B) (x*y) := by
  constructor
  · intro τ
    rw [map_mul,norm_mul,Nat.cast_mul]
    exact mul_le_mul (h.1 τ) (k.1 τ) (norm_nonneg _) (by positivity)
  · rw [Nat.cast_mul,mul_mul_mul_comm]; exact h.2.mul k.2
theorem bounded.add (h : bounded M D x) (k : bounded A B y) : bounded (M+A) (D*B) (x+y) := by
  constructor
  · intro τ
    rw [map_add,Nat.cast_add]
    exact (norm_add_le _ _).trans (add_le_add (h.1 τ) (k.1 τ))
  · rw [mul_add]
    exact (h.mono le_rfl (dvd_mul_right D B)).2.add (k.mono le_rfl (dvd_mul_left B D)).2
theorem bounded.sum {J : Type} (s : Finset J) (f : J → E) (h : ∀ i ∈ s, bounded M D (f i)) :
    bounded (s.card * M) D (∑ i ∈ s, f i) := by
  constructor
  · intro τ
    rw [map_sum,Nat.cast_mul]
    exact (norm_sum_le _ _).trans ((sum_le_sum (fun i hi => (h i hi).1 τ)).trans_eq (by simp))
  · rw [Finset.mul_sum]
    exact IsIntegral.sum _ fun i hi => (h i hi).2

theorem scalar (x : E) : ∃ A D : ℕ, 1 ≤ A ∧ 1 ≤ D ∧ bounded A D x := by
  haveI : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have alg : IsAlgebraic ℤ x := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).restrictScalars ℤ
  obtain ⟨r,hr,h⟩ := alg.exists_integral_multiple
  obtain ⟨M,hM⟩ := (Set.finite_range (fun τ : E →+* ℂ => ‖τ x‖)).bddAbove
  obtain ⟨A,hA⟩ := exists_nat_gt M
  refine ⟨A+1,r.natAbs,by omega,Int.natAbs_pos.mpr hr,fun τ => ?_,?_⟩
  · exact (hM (Set.mem_range_self τ)).trans (by push_cast;linarith)
  · have eq : (r.natAbs:E) = ((|r|:ℤ):E) := by rw [← Int.natCast_natAbs,Int.cast_natCast]
    rw [eq]
    rw [zsmul_eq_mul] at h
    rcases le_total 0 r with hp|hp
    · rwa [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp,Int.cast_neg,neg_mul];exact h.neg

def box (k A D : ℕ) (f : PowerSeries E) := ∀ n < 2^k, bounded A D (coeff n f)
def fixedBox (f : PowerSeries E) :=
  ∃ A D : ℕ, 1 ≤ A ∧ 1 ≤ D ∧ ∀ k, box k (A^(k+1)) D f
variable {f g : PowerSeries E}
theorem fixedBox.poly (p : Polynomial E) : fixedBox p.toPowerSeries := by
  classical
  choose a d ha hd hb using fun n => scalar (p.coeff n)
  let A := p.support.sup a + 1
  let D := ∏ n ∈ p.support, d n
  have ap : 1 ≤ A := Nat.succ_pos _
  refine ⟨A,D,ap,show 0 < D from Finset.prod_pos (s := p.support) (f := d) (fun i _ => hd i),fun k n _ => ?_⟩
  rw [Polynomial.coeff_coe]
  by_cases hn : n ∈ p.support
  · exact (hb n).mono ((le_sup (f := a) hn).trans ((Nat.le_succ _).trans
      (by simpa only [pow_one] using Nat.pow_le_pow_right ap (show 1 ≤ k+1 by omega)))) (dvd_prod_of_mem _ hn)
  · rw [Polynomial.notMem_support_iff.mp hn];exact bounded.zero

theorem fixedBox.mul (h : fixedBox f) (j : fixedBox g) : fixedBox (f*g) := by
  obtain ⟨A,D,ha,hd,hf⟩ := h
  obtain ⟨B,C,hb,hc,hg⟩ := j
  refine ⟨2*(A*B),D*C,one_le_mul_of_one_le_of_one_le (by decide) (one_le_mul_of_one_le_of_one_le ha hb),one_le_mul_of_one_le_of_one_le hd hc,fun k n hn => ?_⟩
  rw [coeff_mul]
  have hb' (i : ℕ × ℕ) (hi : i ∈ antidiagonal n) :
      bounded (A^(k+1)*B^(k+1)) (D*C) (coeff i.1 f * coeff i.2 g) := by
    have := mem_antidiagonal.mp hi
    exact (hf k _ (by omega)).mul (hg k _ (by omega))
  apply (bounded.sum _ _ hb').mono _ dvd_rfl
  rw [Nat.card_antidiagonal,mul_pow,mul_pow]
  exact Nat.mul_le_mul_right _ (by rw [pow_succ];omega)

theorem fixedBox.geo (a : ℕ) (ha : 0 < a) : fixedBox ((1-X^a : PowerSeries E)⁻¹) := by
  let f := (1-X^a : PowerSeries E)⁻¹
  have h : (1-X^a)*f = 1 := PowerSeries.mul_inv_cancel _ (by simp [ha.ne'])
  rw [sub_mul,one_mul] at h
  refine ⟨1,1,le_rfl,le_rfl,fun k n _ => ?_⟩
  rw [one_pow]
  change bounded 1 1 (coeff n f)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e := congrArg (coeff n) h
    rw [map_sub,coeff_X_pow_mul',coeff_one] at e
    by_cases hn : a ≤ n
    · rw [if_pos hn,if_neg (by omega),sub_eq_zero] at e
      rw [e];apply ih (n-a) <;> omega
    · rw [if_neg hn,sub_zero] at e
      rw [e];split
      · exact bounded.one
      · exact bounded.zero
theorem fixedBox.source {l q : ℕ} [Fact l.Prime] {I : Type} {G : I → Type}
    (t : II106.Data l q I G) (i : I) (g : G i) : fixedBox (II107.input t E i g) := by
  unfold II107.input
  apply fixedBox.mul _ (fixedBox.poly _)
  have ha := ((t.ok i).2.2.2.2 g).2.2.1
  simp only [II106.liftP,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_X,
    Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_X]
  generalize t.b i g = b
  induction b with
  | zero => simpa using (fixedBox.poly (1 : Polynomial E))
  | succ b ih =>
    rw [pow_succ,PowerSeries.mul_inv_rev]
    exact (fixedBox.geo _ ha).mul ih
