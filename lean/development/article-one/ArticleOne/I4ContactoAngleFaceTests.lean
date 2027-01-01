import ArticleOne.I4ContactoAngleShiftDrift
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

theorem near_mul_angle {θ δ : ℝ} {a : ℕ} (u : near θ a δ) (k : ℕ) :
    near ((k:ℝ)*θ) a (k*δ) := by
  obtain ⟨j,h⟩ := u
  refine ⟨(k:ℤ)*j,?_⟩
  rw [Int.cast_mul,Int.cast_natCast,show (a:ℝ)*(k*θ)-(k:ℝ)*j=(k:ℝ)*(a*θ-j) by ring,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)

theorem edgeScaledTest {α : Type} (θ : α → ℝ) (l : α → ℕ)
    {q m M P e Λ J n : ℕ} (hq : 0 < q) (pM : 1 ≤ M)
    (room : Λ+e+52 ≤ P)
    (len : ∀ i, l i ≤ M^Λ)
    (le : (n:ℝ) ≤ J*((q:ℝ)^m/(M:ℝ)^P*(M:ℝ)^e))
    (nearEdge : ∃ E : Finset α, E.card ≤ 1 ∧ ∀ δ : ℝ, 0 ≤ δ →
      n ≤ δ*(q:ℝ)^m → ∀ i ∉ E, near (θ i) n δ) :
    ∃ E : Finset α, E.card ≤ 1 ∧ ∀ i ∉ E, near ((l i:ℝ)*θ i) n (J/(M:ℝ)^52) := by
  let δ := (J:ℝ)/(M:ℝ)^(Λ+52)
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have p₁ : 1 ≤ (M:ℝ) := by exact_mod_cast pM
  have est : (J:ℝ)*((q:ℝ)^m/(M:ℝ)^P*(M:ℝ)^e) ≤ δ*(q:ℝ)^m := by
    have e' : (J:ℝ)*((q:ℝ)^m/(M:ℝ)^P*(M:ℝ)^e) = (J:ℝ)*(q:ℝ)^m*(M:ℝ)^e/(M:ℝ)^P := by ring
    rw [e']
    unfold δ
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [mul_assoc ((J:ℝ)*(q:ℝ)^m),← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ p₁ (by omega)) (by positivity)
  have pδ : 0 ≤ δ := by unfold δ;positivity
  obtain ⟨E,cap,b⟩ := nearEdge
  refine ⟨E,cap,fun i hi => ?_⟩
  obtain ⟨j,h⟩ := near_mul_angle (b δ pδ (le.trans est) i hi) (l i)
  have z : ((l i:ℕ):ℝ)*δ ≤ J/(M:ℝ)^52 := by
    have li : (l i:ℝ) ≤ (M:ℝ)^Λ := by exact_mod_cast len i
    refine (mul_le_mul_of_nonneg_right li pδ).trans_eq ?_
    unfold δ
    rw [pow_add]
    field_simp [p.ne']
  exact ⟨j,h.trans z⟩

theorem rayDivisorShift {b M s J u k n : ℕ} (hb : 1 < b) (pM : 0 < M)
    (small : b ≤ M^47) (pu : 0 < u) (uM : u ≤ M) {H : ℝ}
    (pH : 0 < H) (pX : 1 ≤ H/(M:ℝ)^(s+1)) (le : (n:ℝ) ≤ J*H)
    (support : H/(M:ℝ)^s ≤ (u:ℝ)*(b:ℝ)^k) (divides : u*b^k ∣ n)
    {φ : ℝ} (close : near φ (rayPower b (H/(M:ℝ)^(s+1))) (1/(M:ℝ)^(s+100))) :
    near φ n (J/(M:ℝ)^52) := by
  apply r4RayShift hb pM small pH pX le _ close
  refine (rayDivides (M:=(M:ℝ)) (k:=k) hb pu (by exact_mod_cast uM) pX ?_).trans divides
  have p : (M:ℝ) ≠ 0 := by exact_mod_cast pM.ne'
  rw [pow_succ', div_mul_eq_mul_div]
  convert support using 1
  field_simp [p]
