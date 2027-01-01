import BandCandidates
import MinimalSumHeight
import Mathlib.Data.Int.NatAbs

/-! Multiplicative distance of actual band samples in §4.1. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped Classical

/-- The height of the quotient of two smooth indices controls each
prime-exponent difference, including when one of the indices equals 1. -/
theorem bandHeightPrimePower (S : Alphabet) (hs : PrimeSet S) (a b : S →₀ ℕ) (p : S) :
    p.val ^ ((a p : ℤ)-(b p : ℤ)).natAbs ≤
      bandRatioHeight (index S a) (index S b) := by
  let A := index S a
  let B := index S b
  have Ap : 0 < A := indexPos hs a
  have Bp : 0 < B := indexPos hs b
  have prime := hs p p.property
  let g := A.gcd B
  have gp : 0 < g := Nat.gcd_pos_of_pos_left B Ap
  have gA := Nat.gcd_dvd_left A B
  have gB := Nat.gcd_dvd_right A B
  have divA : 0 < A/g := Nat.div_pos (Nat.le_of_dvd Ap gA) gp
  have divB : 0 < B/g := Nat.div_pos (Nat.le_of_dvd Bp gB) gp
  have fA : (A/g).factorization p.val = a p - min (a p) (b p) := by
    rw [Nat.factorization_div gA,Finsupp.tsub_apply,show ((A.gcd B).factorization p.val) = min (a p) (b p) by
      rw [Nat.factorization_gcd Ap.ne' Bp.ne',Finsupp.inf_apply,indexFactor hs,indexFactor hs]]
    simp [A,indexFactor hs]
  have fB : (B/g).factorization p.val = b p - min (a p) (b p) := by
    rw [Nat.factorization_div gB,Finsupp.tsub_apply,show ((A.gcd B).factorization p.val) = min (a p) (b p) by
      rw [Nat.factorization_gcd Ap.ne' Bp.ne',Finsupp.inf_apply,indexFactor hs,indexFactor hs]]
    simp [B,indexFactor hs]
  change _ ≤ max (A/g) (B/g)
  rcases le_total (a p) (b p) with h|h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h]
    exact (Nat.le_of_dvd divB ((prime.pow_dvd_iff_le_factorization divB.ne').mpr
      (by rw [fB,min_eq_left h]))).trans (le_max_right _ _)
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h]
    exact (Nat.le_of_dvd divA ((prime.pow_dvd_iff_le_factorization divA.ne').mpr
      (by rw [fA,min_eq_right h]))).trans (le_max_left _ _)

/-- An excluded ball at the logarithmic scale yields a polynomial
height lower bound on the same pair of indices. -/
theorem bandHeightFromLogSeparation (S : Alphabet) (hs : PrimeSet S)
    (a b : S →₀ ℕ) (L η : ℝ) (large : 1 < L) (hp : 0 < η)
    (sep : η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - (fun p : S => (b p : ℝ)/Real.log L)‖) :
    L^(η * Real.log 2) ≤ (bandRatioHeight (index S a) (index S b) : ℝ) := by
  let T := Real.log L
  have tp : 0 < T := Real.log_pos large
  have ex : ∃ p : S, η ≤ |(a p : ℝ)/T - (b p : ℝ)/T| := by
    by_contra no
    push Not at no
    have lt : ‖(fun p : S => (a p : ℝ)/Real.log L) - (fun p : S => (b p : ℝ)/Real.log L)‖ < η :=
      (pi_norm_lt_iff hp).mpr (fun p => by simpa only [T,Pi.sub_apply,Real.norm_eq_abs] using no p)
    exact sep.not_gt lt
  obtain ⟨p,hp'⟩ := ex
  let n := ((a p : ℤ)-(b p : ℤ)).natAbs
  have bound : η * T ≤ n := by
    have ht := hp'
    rw [← sub_div,abs_div,abs_of_pos tp] at ht
    have e : (n : ℝ) = |(a p : ℝ)-(b p : ℝ)| := by
      change ((((a p : ℤ)-(b p : ℤ)).natAbs : ℕ) : ℝ) = _
      rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    rw [e]
    exact (le_div_iff₀ tp).mp ht
  have prime := hs p p.property
  calc
    L^(η * Real.log 2) = Real.exp (Real.log 2 * (η*T)) := by
      rw [Real.rpow_def_of_pos (zero_lt_one.trans large)]
      congr 1
      dsimp [T]
      ring
    _ ≤ Real.exp (Real.log 2 * n) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left bound (Real.log_nonneg (by norm_num)))
    _ = (2:ℝ)^n := by rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ (p.val : ℝ)^n := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast prime.two_le) _
    _ ≤ _ := by
      have hn : p.val^n ≤ bandRatioHeight (index S a) (index S b) := bandHeightPrimePower S hs a b p
      exact_mod_cast hn

/-- A nonzero integer offset loses at most its absolute value in the
height of the ratio to a target. -/
theorem windowHeightOffset (a b : ℤ) (bn : b ≠ 0) :
    a.natAbs ≤ b.natAbs * bandRatioHeight a b := by
  have p := Int.natAbs_pos.mpr bn
  have gcd := Nat.gcd_dvd_left a.natAbs b.natAbs
  calc
    a.natAbs = (a.natAbs.gcd b.natAbs) * (a.natAbs / a.natAbs.gcd b.natAbs) := (Nat.mul_div_cancel' gcd).symm
    _ ≤ b.natAbs * bandRatioHeight a b := Nat.mul_le_mul
      (Nat.gcd_le_right _ p) (le_max_left _ _)

/-- Multiplying two nonzero smooth indices by positive seed indices
reduces their relative height by at most the larger multiplier. -/
theorem windowHeightMultipliers (a b u v : ℕ) (ap : 0 < a) (_bp : 0 < b)
    (up : 0 < u) (vp : 0 < v) :
    bandRatioHeight a b ≤ max u v * bandRatioHeight (u*a : ℕ) (v*b : ℕ) := by
  let g := a.gcd b
  let h := (u*a).gcd (v*b)
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left b ap
  have hPos : 0 < h := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos up ap)
  have dvd : h ∣ (u*v)*g := by
    rw [← Nat.gcd_mul_left]
    apply Nat.dvd_gcd
    · rw [show (u*v)*a = v*(u*a) by ac_rfl]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left (u*a) (v*b)) v
    · rw [show (u*v)*b = u*(v*b) by ac_rfl]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right (u*a) (v*b)) u
  obtain ⟨m,hm⟩ := dvd
  have mp : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hm; exact (by positivity : 0 < (u*v)*g).ne' hm)
  have aa : a/g * m = v * ((u*a)/h) := by
    have gdiv : g * (a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hdiv : h * ((u*a)/h) = u*a := Nat.mul_div_cancel' (Nat.gcd_dvd_left (u*a) (v*b))
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos up gPos)
    calc
      _ = (u*a)*m := by rw [mul_assoc u g,← mul_assoc g, gdiv]; ac_rfl
      _ = (h*((u*a)/h))*m := congrArg (· * m) hdiv.symm
      _ = (u*v*g)*((u*a)/h) := by rw [hm]; ac_rfl
      _ = (u*g)*(v*((u*a)/h)) := by ac_rfl
  have bb : b/g * m = u * ((v*b)/h) := by
    have gdiv : g * (b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hdiv : h * ((v*b)/h) = v*b := Nat.mul_div_cancel' (Nat.gcd_dvd_right (u*a) (v*b))
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos vp gPos)
    calc
      _ = (v*b)*m := by rw [mul_assoc v g,← mul_assoc g,gdiv]; ac_rfl
      _ = (h*((v*b)/h))*m := congrArg (· * m) hdiv.symm
      _ = (u*v*g)*((v*b)/h) := by rw [hm]; ac_rfl
      _ = (v*g)*(u*((v*b)/h)) := by ac_rfl
  change max (a/g) (b/g) ≤ max u v * max ((u*a)/h) ((v*b)/h)
  exact max_le
    ((Nat.le_mul_of_pos_right _ mp).trans (aa.trans_le (Nat.mul_le_mul (le_max_right _ _) (le_max_left _ _))))
    ((Nat.le_mul_of_pos_right _ mp).trans (bb.trans_le (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))))

/-- A fixed polynomial margin in the separation of two smooth rows
survives the permitted multipliers, on one common tail of scales. -/
theorem windowScaledTargetHeight (S : Alphabet) (hs : PrimeSet S) (η ρ τ c : ℝ)
    (hη : 0 < η) (margin : ρ+τ < η*Real.log 2) :
    ∀ᶠ L : ℝ in atTop, ∀ (a b : S →₀ ℕ) (u v : ℕ), 0 < u → 0 < v →
      (max u v : ℝ) ≤ c*L^ρ →
      η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - (fun p : S => (b p : ℝ)/Real.log L)‖ →
      L^τ < (bandRatioHeight (u*index S a : ℕ) (v*index S b : ℕ) : ℝ) := by
  have exp : 0 < η*Real.log 2-(ρ+τ) := sub_pos.mpr margin
  have limit := (tendsto_rpow_atTop exp).eventually_gt_atTop c
  filter_upwards [limit,eventually_gt_atTop (1:ℝ)] with L growth large
  intro a b u v up vp cap sep
  have lower := bandHeightFromLogSeparation S hs a b L η large hη sep
  have scaled := windowHeightMultipliers (index S a) (index S b) u v
    (indexPos hs a) (indexPos hs b) up vp
  have pos : 0 < L := zero_lt_one.trans large
  have rpos : 0 < L^(ρ+τ) := Real.rpow_pos_of_pos pos _
  have realScaled : (bandRatioHeight (index S a) (index S b) : ℝ) ≤
      (max u v : ℝ)*(bandRatioHeight (u*index S a : ℕ) (v*index S b : ℕ) : ℝ) := by exact_mod_cast scaled
  by_contra no
  have bound : L^(η*Real.log 2) ≤ c*L^(ρ+τ) := by
    calc
      _ ≤ _ := lower.trans realScaled
      _ ≤ (c*L^ρ)*L^τ := mul_le_mul cap (le_of_not_gt no) (Nat.cast_nonneg _) ((show (0:ℝ) ≤ max (u:ℝ) (v:ℝ) by positivity).trans cap)
      _ = _ := by rw [Real.rpow_add pos,mul_assoc]
  have ht := mul_lt_mul_of_pos_right growth rpos
  rw [← Real.rpow_add pos] at ht
  exact ht.not_ge (by simpa only [sub_add_cancel] using bound)

end ArticleI.Manuscript
