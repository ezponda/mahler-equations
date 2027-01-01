import ArticleOne.I4ContactoAngleFourierPhase
import Mathlib.NumberTheory.DiophantineApproximation.Basic
open Real
namespace I4Contacto.Angles
noncomputable section

theorem circleDistance_period (x : ℝ) (k : ℤ) :
    circleDistance (x+k) = circleDistance x := by
  apply le_antisymm
  · have u := round_le (x+(k:ℝ)) (round x+k)
    unfold circleDistance
    push_cast at u
    simpa only [add_sub_add_right_eq_sub] using u
  · have u := round_le x (round (x+(k:ℝ))-k)
    unfold circleDistance
    push_cast at u
    rw [sub_sub_eq_add_sub] at u
    exact u

theorem circleDistance_neg (x : ℝ) : circleDistance (-x) = circleDistance x := by
  apply le_antisymm
  · have u := round_le (-x) (-round x)
    unfold circleDistance
    push_cast at u
    rw [neg_sub_neg] at u
    exact u.trans_eq (abs_sub_comm _ _)
  · have u := round_le x (-round (-x))
    unfold circleDistance
    push_cast at u
    rw [show x-(-(round (-x):ℤ):ℝ) = -(-x-(round (-x):ℤ)) by ring,abs_neg] at u
    exact u

theorem circleDistance_lipschitz (x y : ℝ) :
    |circleDistance x-circleDistance y| ≤ |x-y| := by
  have one (a b : ℝ) : circleDistance a ≤ |a-b|+circleDistance b := by
    refine (round_le a (round b)).trans ?_
    unfold circleDistance
    rw [show a-(round b:ℤ)=(a-b)+(b-(round b:ℤ)) by ring]
    exact abs_add_le _ _
  rw [abs_le]
  constructor
  · rw [abs_sub_comm x y]
    linarith [one y x]
  · linarith [one x y]

theorem circleDistance_unit {x : ℝ} (p : 0 ≤ x) (q : x < 1) :
    circleDistance x = min x (1-x) := by
  unfold circleDistance
  have e : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using And.intro p q)
  rw [abs_sub_round_eq_min,Int.fract,e,Int.cast_zero,sub_zero]

theorem circleDistance_half (x : ℝ) :
    circleDistance x+circleDistance (x+1/2) = 1/2 := by
  let z := Int.fract x
  have p := Int.fract_nonneg x
  have q := Int.fract_lt_one x
  have e : x = z+(⌊x⌋:ℤ) := (Int.fract_add_floor x).symm
  have f : circleDistance x = circleDistance z := by rw [e,circleDistance_period]
  have g : circleDistance (x+1/2) = circleDistance (z+1/2) := by
    rw [show x+1/2=(z+1/2)+(⌊x⌋:ℤ) by exact congrArg (fun x => x+1/2) e |>.trans (by ring),
      circleDistance_period]
  change 0 ≤ z at p
  change z < 1 at q
  rw [f,g,circleDistance_unit p q]
  by_cases h : z < 1/2
  · rw [circleDistance_unit (by linarith) (by linarith),min_eq_left (by linarith : z ≤ 1-z),
      min_eq_right (by linarith : 1-(z+1/2) ≤ z+1/2)]
    ring
  · have ff : z+1/2 = (z-1/2)+((1:ℤ):ℝ) := by push_cast;ring
    rw [ff,circleDistance_period,circleDistance_unit (by linarith) (by linarith),
      min_eq_right (by linarith : 1-z ≤ z),min_eq_left (by linarith : z-1/2 ≤ 1-(z-1/2))]
    ring

theorem scoreDirichlet {M : ℕ} (pM : 2 ≤ M) {x : ℝ}
    (gap : ∀ a : ℕ, 0 < a → a ≤ M → 1/(M:ℝ)^40 < circleDistance (a*x)) :
    ∃ r : ℚ, M < r.den ∧ r.den ≤ M^42 ∧
      |x-(r:ℝ)| ≤ 1/((M:ℝ)^42*(r.den:ℝ)) := by
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have o : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  obtain ⟨r,h,k⟩ := Real.exists_rat_abs_sub_le_and_den_le x (n:=M^42) (Nat.pow_pos (by omega))
  have pr : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.pos
  have z : |(r.den:ℝ)*x-r.num| ≤ 1/(M:ℝ)^42 := by
    have e : (r.den:ℝ)*x-r.num = (r.den:ℝ)*(x-(r:ℝ)) := by
      rw [Rat.cast_def]
      field_simp [pr.ne']
    rw [e,abs_mul,abs_of_nonneg pr.le]
    refine (mul_le_mul_of_nonneg_left h pr.le).trans ?_
    push_cast
    rw [mul_one_div,div_mul_eq_div_div_swap,div_self pr.ne',one_div_le_one_div (by positivity) (by positivity)]
    linarith
  have lower : M < r.den := by
    by_contra! h
    have b := gap r.den r.pos h
    have ee := (round_le ((r.den:ℝ)*x) r.num).trans z
    have k := one_div_le_one_div_of_le (pow_pos p 40) (pow_le_pow_right₀ o (show 40 ≤ 42 by decide))
    exact b.not_ge (ee.trans k)
  refine ⟨r,lower,k,h.trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  push_cast
  nlinarith only [pr]
