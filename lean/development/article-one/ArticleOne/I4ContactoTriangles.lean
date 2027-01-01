import ArticleOne.I4ContactoTransfer
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Int.GCD
open Real
namespace I4Contacto
structure Witness (p q : ℕ) where
  a : ℤ
  b : ℕ
  pos : 0 < b
  i : ℕ
  j : ℕ
  dp : (↑(p^i) : ℤ) ∣ a
  dq : (↑(q^j) : ℤ) ∣ a-(b : ℤ)
variable {p q : ℕ}
def covers (w : Witness p q) (X Y B L : ℝ) :=
  X ≤ (p:ℝ)^w.i*B ∧ Y ≤ (q:ℝ)^w.j*B ∧ |(w.a : ℝ)| *L ≤ X*Y*w.b

theorem determinantLower (cop : p.Coprime q) (u v : Witness p q)
    (ne : u.a*v.b ≠ v.a*u.b) :
    (p:ℝ)^(min u.i v.i)*(q:ℝ)^(min u.j v.j) ≤
      |(u.a:ℝ)*v.b - (v.a:ℝ)*u.b| := by
  let z : ℤ := u.a*v.b-v.a*u.b
  have P : (↑(p^(min u.i v.i)) : ℤ) ∣ z :=
    dvd_sub (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow p (min_le_left _ _))).trans u.dp) _)
      (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow p (min_le_right _ _))).trans v.dp) _)
  have Q : (↑(q^(min u.j v.j)) : ℤ) ∣ z := by
    have e : z = (u.a-u.b)*v.b-(v.a-v.b)*u.b := by unfold z; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow q (min_le_left _ _))).trans u.dq) _)
      (dvd_mul_of_dvd_left ((Int.natCast_dvd_natCast.mpr
      (pow_dvd_pow q (min_le_right _ _))).trans v.dq) _)
  have a : p^(min u.i v.i) ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr P
  have b : q^(min u.j v.j) ∣ z.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr Q
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr (show z ≠ 0 from sub_ne_zero.mpr ne))
    (((cop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd a b)
  have e : (z.natAbs : ℝ) = |(u.a:ℝ)*v.b-(v.a:ℝ)*u.b| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    simp [z]
  rw [← e]
  exact_mod_cast h

lemma minPow {x B : ℝ} {a b : ℕ} (u : x ≤ (p:ℝ)^a*B) (v : x ≤ (p:ℝ)^b*B) :
    x ≤ (p:ℝ)^(min a b)*B := by
  rcases le_total a b with h|h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem disjointWitness (cop : p.Coprime q) (u v : Witness p q)
    {X Y B L H : ℝ} (px : 0 < X) (py : 0 < Y)
    (gap : 2*B^2*H^2 < L) (hu : (u.b:ℝ) ≤ H) (hv : (v.b:ℝ) ≤ H)
    (a : covers u X Y B L) (b : covers v X Y B L) : u.a*v.b = v.a*u.b := by
  by_contra ne
  have dl := determinantLower cop u v ne
  have lo : X*Y ≤ |(u.a:ℝ)*v.b-(v.a:ℝ)*u.b| *B^2 := by
    refine (mul_le_mul (minPow a.1 b.1) (minPow a.2.1 b.2.1) py.le
      (px.le.trans (minPow a.1 b.1))).trans ?_
    rw [mul_mul_mul_comm,← sq]
    exact mul_le_mul_of_nonneg_right dl (sq_nonneg _)
  have pl : 0 < L := lt_of_le_of_lt (by positivity) gap
  have hi : |(u.a:ℝ)*v.b-(v.a:ℝ)*u.b| *L ≤ 2*(X*Y)*H^2 := by
    have t := abs_sub (u.a*(v.b:ℝ)) (v.a*(u.b:ℝ))
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg v.b : (0:ℝ) ≤ v.b),abs_of_nonneg (Nat.cast_nonneg u.b : (0:ℝ) ≤ u.b)] at t
    apply (mul_le_mul_of_nonneg_right t pl.le).trans
    have d := mul_le_mul hu hv (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hu)
    rw [add_mul,mul_right_comm _ (v.b:ℝ),mul_right_comm _ (u.b:ℝ)]
    exact (add_le_add (mul_le_mul_of_nonneg_right a.2.2 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right b.2.2 (Nat.cast_nonneg _))).trans
      (by nlinarith [mul_le_mul_of_nonneg_left d (mul_pos px py).le])
  have t := mul_lt_mul_of_pos_left gap (mul_pos px py)
  nlinarith [mul_le_mul_of_nonneg_right lo pl.le,mul_le_mul_of_nonneg_right hi (sq_nonneg B)]

def failedWitness (i j h : ℕ) (pos : 0 < h) (A B k : ℤ)
    (bez : A*(q:ℤ)^j-B*(p:ℤ)^i=1) : Witness p q where
  a := (p:ℤ)^i*(k*(q:ℤ)^j-h*B)
  b := h
  pos := pos
  i := i
  j := j
  dp := by rw [Nat.cast_pow]; exact dvd_mul_right _ _
  dq := by
    rw [Nat.cast_pow]
    refine ⟨k*(p:ℤ)^i-h*A,?_⟩
    linear_combination h * bez

lemma failureBound {P Q h A k ε : ℝ} (p₀ : 0 < P) (q₀ : 0 < Q) (h₀ : 1 ≤ h)
    (scale : 1 ≤ P*Q*ε) (failure : |h*(A/P)-k| ≤ ε) :
    |h-(h*A-k*P)*Q| ≤ 2*P*Q*ε*h := by
  have t := mul_le_mul_of_nonneg_right failure p₀.le
  rw [← abs_of_pos p₀] at t
  rw [← abs_mul,abs_of_pos p₀,sub_mul,mul_assoc,div_mul_cancel₀ _ p₀.ne'] at t
  have u := abs_sub h ((h*A-k*P)*Q)
  rw [abs_of_pos (show 0<h by linarith),abs_mul,abs_of_pos q₀] at u
  nlinarith [mul_le_mul_of_nonneg_right t q₀.le,mul_le_mul_of_nonneg_left scale
    (show 0 ≤ h by linarith),mul_le_mul_of_nonneg_left h₀ (show 0 ≤ P*Q*ε by linarith)]

theorem oneBad {ι : Type*} (X V : ι → ℝ) (M L Q U W : ℝ)
    (size : M ≤ U+W+L) (round : ∀ i, X i+V i < M+Q)
    (space : ∀ i j, i ≠ j → L+Q ≤ |X i-X j|) :
    ∀ i j, U < X i → W < V i → U < X j → W < V j → i=j := by
  intro i j ui vi uj vj
  by_contra ne
  have e := space i j ne
  by_cases h : X i ≤ X j
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at e
    linarith [round j]
  · rw [abs_of_nonneg (by linarith : 0 ≤ X i-X j)] at e
    linarith [round i]
