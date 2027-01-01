import Lattices.Fields
/-! Names using only pairs of rationals. A valid name at time t has
absolute error at most 2^(-t). Invalid syntax also runs to completion. -/
namespace Cert
abbrev G := ℚ × ℚ
def rat (a : ℚ) : G := (a,0)
def plus (x y : G) : G := (x.1+y.1,x.2+y.2)
def times (x y : G) : G := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def mag (x : G) : ℚ := |x.1| + |x.2|
noncomputable def val (x : G) : ℂ := (x.1:ℂ) + x.2*Complex.I
@[simp] lemma re (x : G) : (val x).re = (x.1:ℝ) := by simp [val]
@[simp] lemma im (x : G) : (val x).im = (x.2:ℝ) := by simp [val]
@[simp] lemma rat_val (x : ℚ) : val (rat x) = (x:ℂ) := by simp [rat,val]
@[simp] lemma add_val (x y : G) : val (plus x y) = val x + val y := by
  apply Complex.ext <;> simp [plus]
@[simp] lemma mul_val (x y : G) : val (times x y) = val x * val y := by
  apply Complex.ext <;> simp [times]
lemma major (x : G) : ‖val x‖ ≤ (mag x:ℝ) := by
  simpa [mag] using Complex.norm_le_abs_re_add_abs_im (val x)
lemma minor (x : G) : (mag x:ℝ) ≤ 2*‖val x‖ := by
  have a := Complex.abs_re_le_norm (val x)
  have b := Complex.abs_im_le_norm (val x)
  rw [re] at a
  rw [im] at b
  simp only [mag,Rat.cast_add,Rat.cast_abs]
  linarith

lemma dense (x : ℂ) {e : ℝ} (he : 0 < e) : ∃ g : G, ‖val g - x‖ < e := by
  obtain ⟨a,l,h⟩ := exists_rat_btwn (show x.re < x.re + e/2 by linarith)
  obtain ⟨b,r,s⟩ := exists_rat_btwn (show x.im < x.im + e/2 by linarith)
  refine ⟨(a,b),(Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  simp only [Complex.sub_re,Complex.sub_im,re,im]
  rw [abs_of_pos (sub_pos.mpr l),abs_of_pos (sub_pos.mpr r)]
  linarith

abbrev Name := ℕ → G
noncomputable def tol (n : ℕ) := (1/2:ℝ)^n
def Rep (a : Name) (x : ℂ) := ∀ t, ‖val (a t) - x‖ ≤ tol t
lemma positive (t : ℕ) : 0 < tol t := by unfold tol; positivity
lemma unit (t : ℕ) : tol t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma half (t : ℕ) : tol (t+1) = tol t / 2 := by unfold tol; rw [pow_succ]; ring
lemma shift (t s : ℕ) {c : ℝ} (hc : c ≤ s) : c * tol (t+s) ≤ tol t := by
  have h : c ≤ 2^s := hc.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le)
  calc
    _ ≤ 2^s * tol (t+s) := mul_le_mul_of_nonneg_right h (positive _).le
    _ = _ := by unfold tol; rw [pow_add,mul_left_comm,← mul_pow]; norm_num

def const (g : G) : Name := fun _ => g
lemma literal (g : G) : Rep (const g) (val g) := fun t => by
  simpa [const] using (positive t).le
def zero := const (rat 0)
def one := const (rat 1)
lemma zero_ok : Rep zero 0 := by simpa [zero] using literal (rat 0)
lemma one_ok : Rep one 1 := by simpa [one] using literal (rat 1)
def add (a b : Name) : Name := fun t => plus (a (t+1)) (b (t+1))
def cost (a b : Name) : ℕ := ⌈mag (a 0) + mag (b 0) + 4⌉₊
def mul (a b : Name) : Name := fun t =>
  let u := t + cost a b
  times (a u) (b u)

variable {a b : Name} {x y : ℂ}
lemma Rep.add_ok (ha : Rep a x) (hb : Rep b y) : Rep (add a b) (x+y) := by
  intro t
  rw [add,add_val,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (ha _) (hb _)).trans (by rw [half]; linarith))

lemma Rep.bound (ha : Rep a x) : ‖x‖ ≤ (mag (a 0):ℝ) + 1 := by
  have h := norm_le_norm_sub_add x (val (a 0))
  rw [norm_sub_rev] at h
  linarith [major (a 0),ha 0,unit 0]

lemma Rep.mul_ok (ha : Rep a x) (hb : Rep b y) : Rep (mul a b) (x*y) := by
  intro t
  let u := t + cost a b
  have h : ‖val (a u)‖ + ‖y‖ ≤ (cost a b:ℝ) := by
    have c := Nat.le_ceil (mag (a 0) + mag (b 0) + 4)
    have d : (mag (a 0):ℝ) + (mag (b 0):ℝ) + 4 ≤ (cost a b:ℝ) := by
      unfold cost
      exact_mod_cast c
    linarith [ha.bound,hb.bound,norm_le_norm_sub_add (val (a u)) x,ha u,unit u]
  change ‖val (times (a u) (b u)) - x*y‖ ≤ tol t
  rw [mul_val,show val (a u)*val (b u) - x*y =
    val (a u)*(val (b u)-y) + y*(val (a u)-x) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hb u) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (ha u) (norm_nonneg _))).trans
  rw [← add_mul]
  exact shift _ _ h

def power (a : Name) : ℕ → Name
| 0 => one
| j+1 => mul (power a j) a
lemma Rep.power_ok (ha : Rep a x) (j : ℕ) : Rep (power a j) (x^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one_ok
  | succ j ih => rw [pow_succ]; exact ih.mul_ok ha

def total (a : ℕ → Name) : ℕ → Name
| 0 => zero
| j+1 => add (total a j) (a j)
lemma total_ok {a : ℕ → Name} {x : ℕ → ℂ} {n : ℕ}
    (h : ∀ i < n, Rep (a i) (x i)) : Rep (total a n) (∑ i ∈ Finset.range n, x i) := by
  induction n with
  | zero => simpa [total] using zero_ok
  | succ j ih =>
    rw [Finset.sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add_ok (h j (by omega))
end Cert
