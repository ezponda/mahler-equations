import ArticleOne.I4DescensoScalarStep
import ArticleOne.I4DescensoMark
import Mathlib.NumberTheory.NumberField.House

namespace I4Descenso.Scalar
open NumberField Finset Real
open scoped Classical
noncomputable section

variable {L : Type*} [Field L] [NumberField L]

/-- Product-formula lower bound for an integral element with a common
archimedean logarithmic bound. -/
theorem integralPlaceLower {a : L} (integral : IsIntegral ℤ a) (nz : a ≠ 0)
    {H : ℝ} (pos : 0 ≤ H) (arch : ∀ v : InfinitePlace L, v a ≤ exp H)
    (v : Place L) : exp (-(placeDegree L:ℝ)*H) ≤ mag v a := by
  have p := mag_pos v nz
  rw [← exp_log p]
  apply exp_le_exp.mpr
  have sumDegree : (∑ w : InfinitePlace L, (w.mult : ℝ)*H) = (placeDegree L:ℝ)*H := by
    rw [← sum_mul,← Nat.cast_sum]
    rfl
  cases v with
  | inr v =>
    have h := allPlaces a {v} (fun _ => H) (fun w => log (w a)) arch
      (fun w _ => by rw [exp_log (map_pos_of_ne_zero w nz)])
      (fun w _ => Mark.finiteIntegral integral w) nz
    rw [sum_singleton,sumDegree] at h
    change 0 ≤ _ + log (mag (.inr v) a) at h
    linarith
  | inl v =>
    change -(placeDegree L:ℝ)*H ≤ log (v a)
    by_cases nonnegative : 0 ≤ log (v a)
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) pos).trans nonnegative
    have av (w : InfinitePlace L) : w a ≤ exp (if w = v then log (v a) else H) := by
      split_ifs with h
      · subst w; rw [exp_log (show 0 < v a from mag_pos (.inl v) nz)]
      · exact arch w
    have h := allPlaces a ∅ (fun w => if w = v then log (v a) else H) (fun _ => 0)
      av (by simp) (fun w _ => Mark.finiteIntegral integral w) nz
    have mult : (1:ℝ) ≤ v.mult := by exact_mod_cast v.mult_pos
    have each (w : InfinitePlace L) :
        (w.mult:ℝ) * (if w = v then log (v a) else H) ≤
          (w.mult:ℝ)*H + (if w = v then log (v a) else 0) := by
      by_cases e : w = v
      · subst w
        rw [ite_eq_left (Eq.refl v),ite_eq_left (Eq.refl v)]
        have hl := mul_le_mul_of_nonpos_right mult (le_of_not_ge nonnegative)
        linarith [mul_nonneg (show (0:ℝ) ≤ v.mult by positivity) pos]
      · simp [e]
    have bound := Finset.sum_le_sum (s := (univ : Finset (InfinitePlace L))) (fun w _ => each w)
    rw [sum_add_distrib,sumDegree,Finset.sum_ite_eq',ite_eq_left (mem_univ v)] at bound
    rw [sum_empty,add_zero] at h
    linarith

theorem uniformPolynomialNorm {E : Type*} [NormedField E] [CharZero E]
    (intnorm : ∀ n : ℤ, ‖(n:E)‖ ≤ (n.natAbs:ℝ)) {D : ℕ} {t : E} {C : ℝ}
    (c : 1 ≤ C) (ht : ‖t‖ ≤ C) {q : Polynomial ℤ} (deg : q.natDegree ≤ D) :
    ‖q.eval₂ (Int.castRingHom E) t‖ ≤ (D+1:ℝ) * C^D * exp (uniHeight q) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (n := D+1) (by omega)]
  have b : ∀ n, (q.coeff n).natAbs ≤ uniSize q := by
    intro n
    by_cases h : q.coeff n = 0
    · simp [h]
    · exact le_sup (f := fun n => (q.coeff n).natAbs) (Polynomial.mem_support_iff.mpr h)
  have e : exp (uniHeight q) = max 2 (uniSize q : ℝ) :=
    exp_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ range (D+1), (C^D * exp (uniHeight q)) := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul,norm_pow]
      have m := (intnorm (q.coeff n)).trans
        ((Nat.cast_le.mpr (b n)).trans (show (uniSize q:ℝ) ≤ exp (uniHeight q) by rw [e]; exact le_max_right _ _))
      have z := (pow_le_pow_left₀ (norm_nonneg _) ht _).trans
        (pow_le_pow_right₀ c (Nat.lt_succ_iff.mp (mem_range.mp hn)))
      rw [mul_comm (C^D)]
      exact mul_le_mul m z (pow_nonneg (norm_nonneg _) _) (exp_pos _).le
    _ = _ := by simp [Nat.cast_add,mul_assoc]

omit [NumberField L] in
/-- Clear one fixed denominator to the entire degree budget, uniformly in q. -/
theorem integralScaledEvaluation {y : L} {s : ℤ} (integral : IsIntegral ℤ ((s:L)*y))
    {D : ℕ} {q : Polynomial ℤ} (deg : q.natDegree ≤ D) :
    IsIntegral ℤ ((s:L)^D * q.eval₂ (Int.castRingHom L) y) := by
  rw [Polynomial.eval₂_eq_sum_range' _ (n := D+1) (by omega),mul_sum]
  apply IsIntegral.sum
  intro j hj
  have le : j ≤ D := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have id : (s:L)^D * (q.coeff j : L) * y^j =
      ((q.coeff j * s^(D-j) : ℤ):L) * (((s:L)*y)^j) := by
    push_cast
    rw [mul_pow]
    nth_rw 1 [← Nat.sub_add_cancel le]
    rw [pow_add]
    ring
  change IsIntegral ℤ ((s:L)^D * ((q.coeff j:L) * y^j))
  rw [← mul_assoc,id]
  exact (isIntegral_intCast (R := ℤ) (q.coeff j * s^(D-j))).mul (integral.pow _)

private theorem intAbsCast (n : ℤ) : |(n:ℝ)| = (n.natAbs:ℝ) := by
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]

/-- The Liouville estimate at every standard place of the number field
of a fixed algebraic value. -/
theorem numberFieldLiouville (y : L) (D : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (v : Place L) (q : Polynomial ℤ), q.natDegree ≤ D →
      q.eval₂ (Int.castRingHom L) y ≠ 0 →
      exp (- (B * (1 + uniHeight q))) ≤ mag v (q.eval₂ (Int.castRingHom L) y) := by
  have ya := (IsFractionRing.isAlgebraic_iff ℤ ℚ L).mpr (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨s,snz,si⟩ := ya.exists_integral_multiple
  have sCast : (s:L) ≠ 0 := Int.cast_ne_zero.mpr snz
  have sint : IsIntegral ℤ ((s:L)*y) := by simpa [Algebra.smul_def] using si
  let C := max 1 (house y)
  have cp : 1 ≤ C := le_max_left _ _
  let T := (s.natAbs:ℝ)
  have tp : 1 ≤ T := by
    change (1:ℝ) ≤ s.natAbs
    exact_mod_cast (show 1 ≤ s.natAbs from Int.natAbs_pos.mpr snz)
  let H₀ := D * log T + log ((D+1:ℝ)*C^D)
  have H₀p : 0 ≤ H₀ := by
    apply add_nonneg (mul_nonneg (by positivity) (log_nonneg tp))
    apply log_nonneg
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) D]) (one_le_pow₀ cp)
  let B := ((placeDegree L:ℝ)+1) * (1 + H₀ + D * log T)
  have d0 : 0 ≤ (placeDegree L:ℝ) := Nat.cast_nonneg _
  have dt : 0 ≤ D*log T := mul_nonneg (Nat.cast_nonneg _) (log_nonneg tp)
  have cp0 : 0 < C := lt_of_lt_of_le zero_lt_one cp
  have Bp : 0 < B := by unfold B; positivity
  refine ⟨B,Bp,?_⟩
  intro v q deg qnz
  let a := q.eval₂ (Int.castRingHom L) y
  let u := (s:L)^D * a
  let H := H₀ + uniHeight q
  have hh : 0 ≤ uniHeight q := log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
  have Hp : 0 ≤ H := add_nonneg H₀p hh
  have arch (w : InfinitePlace L) : w u ≤ exp H := by
    rw [← InfinitePlace.norm_embedding_eq]
    change ‖w.embedding ((s:L)^D * a)‖ ≤ _
    rw [map_mul,map_pow,map_intCast,norm_mul,norm_pow,Complex.norm_intCast]
    have ee : w.embedding a = q.eval₂ (Int.castRingHom ℂ) (w.embedding y) := by
      unfold a
      rw [Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext fun n => map_intCast w.embedding n
    rw [ee]
    have hu := uniformPolynomialNorm (E := ℂ) (fun n => by rw [Complex.norm_intCast,intAbsCast]) cp
      ((norm_embedding_le_house y w.embedding).trans (le_max_right _ _)) deg
    have base := mul_le_mul_of_nonneg_left hu (show 0 ≤ T^D by positivity)
    have abs : |(s:ℝ)| = T := intAbsCast s
    rw [abs]
    apply base.trans
    unfold H H₀
    rw [exp_add,exp_add,exp_nat_mul,exp_log (by linarith : 0 < T),
      exp_log (by positivity : 0 < (D+1:ℝ)*C^D)]
    ring_nf
    exact le_rfl
  have lower := integralPlaceLower (integralScaledEvaluation sint deg)
    (mul_ne_zero (pow_ne_zero _ sCast) qnz) Hp arch v
  have sUpper : mag v (s:L) ≤ T := by
    cases v with
    | inl w => exact (infiniteInt w s).le
    | inr w => exact (finiteInt w s).trans tp
  have scaled : mag v u ≤ T^D * mag v a := by
    have mult : mag v u = (mag v (s:L))^D * mag v a := by
      cases v <;> simp [u,mag,map_mul,map_pow]
    rw [mult]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mag_pos v sCast).le sUpper _) (mag_pos v qnz).le
  have goal : exp (-(placeDegree L:ℝ)*H - D*log T) ≤ mag v a := by
    have tpow : 0 < T^D := pow_pos (by linarith) _
    rw [exp_sub,exp_nat_mul,exp_log (by linarith : 0 < T)]
    exact (div_le_iff₀ tpow).mpr (by simpa only [mul_comm] using lower.trans scaled)
  apply le_trans (exp_le_exp.mpr _) goal
  let U := (1 + H₀ + D*log T) * (1 + uniHeight q)
  have hU : H ≤ U := by
    unfold H U
    nlinarith [mul_nonneg H₀p hh,mul_nonneg dt hh]
  have hsU : D*log T ≤ U := by
    unfold U
    nlinarith [mul_nonneg H₀p hh,mul_nonneg dt hh]
  have total : (placeDegree L:ℝ)*H + D*log T ≤ B*(1 + uniHeight q) := by
    calc
      _ ≤ (placeDegree L:ℝ)*U + U := add_le_add (mul_le_mul_of_nonneg_left hU d0) hsU
      _ = _ := by unfold U B; ring
  linarith

end
end I4Descenso.Scalar
