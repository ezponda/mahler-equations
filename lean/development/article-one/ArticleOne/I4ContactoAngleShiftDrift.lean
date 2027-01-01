import ArticleOne.I4ContactoAngleRay
import ArticleOne.I4ContactoAnglePhase
open Real
namespace I4Contacto.Angles
noncomputable section

theorem near_natMul {θ δ : ℝ} {a : ℕ} (u : near θ a δ) (k : ℕ) :
    near θ (k*a) (k*δ) := by
  obtain ⟨j,h⟩ := u
  refine ⟨(k:ℤ)*j,?_⟩
  push_cast
  rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)

theorem rayPower_lower {b : ℕ} (hb : 1 < b) {X : ℝ} (pX : 1 ≤ X) :
    X < (b:ℝ)*rayPower b X := by
  have p : 0 < log b := log_pos (by exact_mod_cast hb)
  have ex := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one (log X/log b))
  have h := exp_lt_exp.mpr ex
  rw [exp_log (by linarith : 0 < X),add_mul,exp_add,exp_nat_mul,one_mul,
    exp_log (by exact_mod_cast (show 0 < b by omega)),mul_comm] at h
  simpa only [rayPower,Nat.cast_pow] using h

theorem rayShiftDrift {b M s J n : ℕ} (hb : 1 < b) (pM : 0 < M) {H : ℝ}
    (pH : 0 < H) (pX : 1 ≤ H/(M:ℝ)^(s+1)) (le : (n:ℝ) ≤ J*H)
    {θ τ : ℝ} (pt : 0 ≤ τ)
    (divides : rayPower b (H/(M:ℝ)^(s+1)) ∣ n)
    (nearR : near θ (rayPower b (H/(M:ℝ)^(s+1))) τ) :
    near θ n (J*b*(M:ℝ)^(s+1)*τ) := by
  obtain ⟨k,eq⟩ := divides
  have p : 0 < (M:ℝ)^(s+1) := by positivity
  have q := (mul_le_mul_of_nonneg_left (rayPower_lower hb pX).le (Nat.cast_nonneg k))
  have kX : (k:ℝ)*(H/(M:ℝ)^(s+1)) ≤ J*H*b := by
    refine q.trans ?_
    have e : (k:ℝ)*((b:ℝ)*rayPower b (H/(M:ℝ)^(s+1))) = (n:ℝ)*b := by
      rw [eq,Nat.cast_mul]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg b)
  rw [← mul_div_assoc,div_le_iff₀ p] at kX
  have kM : (k:ℝ) ≤ J*b*(M:ℝ)^(s+1) := by
    apply le_of_mul_le_mul_right _ pH
    convert kX using 1 <;> ring
  obtain ⟨j,hj⟩ := near_natMul nearR k
  rw [mul_comm k,← eq] at hj
  exact ⟨j,hj.trans (mul_le_mul_of_nonneg_right kM pt)⟩

theorem r4RayShift {b M s J n : ℕ} (hb : 1 < b) (pM : 0 < M) (small : b ≤ M^47)
    {H : ℝ} (pH : 0 < H) (pX : 1 ≤ H/(M:ℝ)^(s+1)) (le : (n:ℝ) ≤ J*H)
    {θ : ℝ} (divides : rayPower b (H/(M:ℝ)^(s+1)) ∣ n)
    (nearR : near θ (rayPower b (H/(M:ℝ)^(s+1))) (1/(M:ℝ)^(s+100))) :
    near θ n (J/(M:ℝ)^52) := by
  obtain ⟨k,g⟩ := rayShiftDrift hb pM pH pX le (by positivity) divides nearR
  have m : (0:ℝ) < M := Nat.cast_pos.mpr pM
  have b : (b:ℝ) ≤ (M:ℝ)^47 := by exact_mod_cast small
  refine ⟨k,g.trans ?_⟩
  rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have l := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg J)) (show (0:ℝ) ≤ (M:ℝ)^(s+1)*(M:ℝ)^52 by positivity)
  rw [← mul_assoc] at l
  convert l using 1
  ring
