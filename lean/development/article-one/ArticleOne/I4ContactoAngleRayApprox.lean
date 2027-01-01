import ArticleOne.I4ContactoAngleHeightRows
import ArticleOne.I4ContactoDirections
open ArticleI Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section
variable {S : Alphabet}

def powerQuotient (a : Expn S) (X M : ℝ) (e : ℕ) : Expn S :=
  (⌊log (X*M^e)/log (index S a)⌋₊ - ⌊log X/log (index S a)⌋₊) • a

lemma indexNsmul (a : Expn S) (e : ℕ) : index S (e • a) = index S a ^ e := by
  induction e with
  | zero => simp [index]
  | succ e ih => rw [succ_nsmul,indexAdd,ih,pow_succ]

theorem quotientFormula (a : Expn S) (base : 1 < index S a)
    {X M : ℝ} (px : 0 < X) (pM : 1 ≤ M) (e : ℕ) :
    index S (powerQuotient a X M e) * rayPower (index S a) X =
      rayPower (index S a) (X*M^e) := by
  have b : 0 ≤ log (index S a) := log_natCast_nonneg _
  have l : X ≤ X*M^e := le_mul_of_one_le_right px.le (one_le_pow₀ pM)
  have f : ⌊log X/log (index S a)⌋₊ ≤ ⌊log (X*M^e)/log (index S a)⌋₊ :=
    Nat.floor_mono (div_le_div_of_nonneg_right (log_le_log px l) b)
  rw [powerQuotient,indexNsmul,rayPower,rayPower,← pow_add,Nat.sub_add_cancel f]

theorem quotientApprox (hs : PrimeSet S) (a : Expn S) (base : 1 < index S a)
    {X M : ℝ} (px : 1 ≤ X) (pM : 1 ≤ M) (e : ℕ) (p : S) :
    |((powerQuotient a X M e) p:ℝ)*log p.val - e*log M*Effective.direction a p| ≤
      log (index S a) := by
  let L := log (index S a)
  have pl : 0 < L := log_pos (by exact_mod_cast base)
  have pm : 0 < M := by linarith
  have px' : 0 < X := by linarith
  let u := log X/L
  let y := log (X*M^e)/L
  have pu : 0 ≤ u := div_nonneg (log_nonneg px) pl.le
  have uy : u ≤ y := div_le_div_of_nonneg_right
    (log_le_log px' (le_mul_of_one_le_right px'.le (one_le_pow₀ pM))) pl.le
  have d : ⌊u⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono uy
  have gap : y-u = e*log M/L := by
    unfold u y
    rw [log_mul px'.ne' (pow_ne_zero _ pm.ne'),log_pow]
    ring
  have le : |((⌊y⌋₊ - ⌊u⌋₊:ℕ):ℝ) - (y-u)| ≤ 1 := by
    rw [Nat.cast_sub d,abs_le]
    constructor <;> linarith [Nat.floor_le pu,Nat.floor_le (pu.trans uy),
      Nat.lt_floor_add_one u,Nat.lt_floor_add_one y]
  let w := (a p:ℝ)*log p.val
  have wp : 0 ≤ w := by unfold w; positivity
  have bound : w ≤ L := by
    unfold w L
    rw [Effective.logProduct hs a]
    exact single_le_sum (f:=fun i : S => (a i:ℝ)*log i.val) (fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) (mem_univ p)
  unfold powerQuotient Effective.direction
  change |((⌊y⌋₊ - ⌊u⌋₊:ℕ) • a) p * log p.val - _| ≤ L
  simp only [Finsupp.nsmul_apply,nsmul_eq_mul,Nat.cast_mul, Nat.cast_ofNat]
  have eq : ((⌊y⌋₊ - ⌊u⌋₊:ℕ):ℝ)*(a p:ℝ)*log p.val -
      e*log M*((a p:ℝ)*log p.val/L) =
      (((⌊y⌋₊ - ⌊u⌋₊:ℕ):ℝ)-(y-u))*w := by rw [gap];unfold w; ring
  change |((⌊y⌋₊ - ⌊u⌋₊:ℕ):ℝ)*(a p:ℝ)*log p.val - e*log M*((a p:ℝ)*log p.val/L)| ≤ L
  rw [eq,abs_mul,abs_of_nonneg wp]
  exact (mul_le_of_le_one_left wp le).trans bound
