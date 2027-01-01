import WindowTargetHeight

/-! Passing from excluded normalized ray directions to separated actual
multiplicative indices. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- If a point has weight close to one and stays away from a normalized
nonnegative ray direction, it also stays a fixed distance from every
nonnegative point on that ray. -/
theorem windowAwayFromRay {S : Type} [Fintype S] (w : S → ℝ) (W m η : ℝ)
    (hm : 0 < m) (lower : ∀ p, m ≤ w p) (hW : 0 ≤ W) (sumBound : ∑ p,w p ≤ W)
    (hη : 0 < η) (v a : S → ℝ) (vn : ∀ p, 0 ≤ v p) (unit : ∑ p,w p*v p = 1)
    (weight : |(∑ p,w p*a p)-1| ≤ m*η/4) (away : η ≤ ‖a-v‖) :
    ∀ r : ℝ, η*m/(4*(W+m)) ≤ ‖a-(r • v)‖ := by
  have Wm : 0 < W+m := add_pos_of_nonneg_of_pos hW hm
  let δ := η*m/(4*(W+m))
  have dp : 0 < δ := div_pos (mul_pos hη hm) (by positivity)
  have vnBound (p : S) : v p ≤ 1/m := by
    apply (le_div_iff₀ hm).mpr
    have one : w p*v p ≤ 1 := unit ▸ single_le_sum (fun q _ =>
      mul_nonneg (hm.le.trans (lower q)) (vn q)) (mem_univ p)
    simpa [mul_comm] using (mul_le_mul_of_nonneg_right (lower p) (vn p)).trans one
  have vnorm : ‖v‖ ≤ 1/m := by
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/m)).mpr
    intro p
    simpa [Real.norm_eq_abs,abs_of_nonneg (vn p)] using vnBound p
  intro r
  change δ ≤ ‖a-(r • v)‖
  by_contra no
  have lt := lt_of_not_ge no
  have wc : |(∑ p,w p*(a p-r*v p))| ≤ W*δ := by
    calc
      _ ≤ ∑ p, |w p*(a p-r*v p)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, w p*δ := sum_le_sum fun p _ => by
        rw [abs_mul,abs_of_nonneg (hm.le.trans (lower p))]
        exact mul_le_mul_of_nonneg_left
          ((pi_norm_lt_iff dp).mp lt p |>.le |> (by
            simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using ·))
          (hm.le.trans (lower p))
      _ = (∑ p,w p)*δ := (sum_mul _ _ _).symm
      _ ≤ W*δ := mul_le_mul_of_nonneg_right sumBound dp.le
  have split : (∑ p,w p*(a p-r*v p)) = (∑ p,w p*a p)-r := by
    simp only [mul_sub,sum_sub_distrib]
    have eq : (∑ p,w p*(r*v p)) = r := by
      calc
        _ = ∑ p,r*(w p*v p) := sum_congr rfl fun _ _ => by ring
        _ = r := by rw [← mul_sum,unit,mul_one]
    rw [eq]
  rw [split] at wc
  have r1 : |r-1| ≤ W*δ+m*η/4 := by
    have e : r-1 = (r-(∑ p,w p*a p))+((∑ p,w p*a p)-1) := by ring
    rw [e]
    apply (abs_add_le ..).trans
    rw [abs_sub_comm r]
    exact add_le_add wc weight
  have res : ‖(r • v)-v‖ ≤ (W*δ+m*η/4)*(1/m) := by
    have eq : r • v-v = (r-1) • v := by rw [sub_smul,one_smul]
    rw [eq,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul r1 vnorm (norm_nonneg _) (by positivity)
  have ht := norm_add_le (a-r • v) (r • v-v)
  rw [sub_add_sub_cancel] at ht
  have sum : η ≤ δ + (W*δ+m*η/4)*(1/m) := away.trans
    (ht.trans (add_le_add lt.le res))
  have e : δ + (W*δ+m*η/4)*(1/m) = η/2 := by
    dsimp [δ]
    field_simp [hm.ne',Wm.ne']
    <;> ring
  rw [e] at sum
  linarith

/-- The excluded direction of a smooth ray controls the height of the
quotient with any point of that ray. The exponent and scale threshold
are independent of both the candidate and the ray's primitive vector. -/
theorem windowUniformHeightFromRay (S : Alphabet) (hs : PrimeSet S) (C η : ℝ)
    (hC : 1 < C) (hη : 0 < η) : ∃ (Δ L₀ : ℝ), 0 < Δ ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, ∀ (a u : S →₀ ℕ), u ≠ 0 →
        L ≤ (index S a : ℝ) → (index S a : ℝ) ≤ C*L →
        η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) -
          (fun p : S => (u p : ℝ)/(∑ q : S, Real.log (q.val : ℝ)*(u q : ℝ)))‖ →
        ∀ n : ℕ, L^Δ ≤ (bandRatioHeight (index S a) (index S (n • u)) : ℝ) := by
  let w (p : S) := Real.log (p.val : ℝ)
  let W := ∑ p : S, w p
  let m := Real.log 2
  have hm : 0 < m := Real.log_pos (by norm_num)
  have lower (p : S) : m ≤ w p := by
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (hs p p.property).two_le)
  have hW : 0 ≤ W := sum_nonneg fun p _ => hm.le.trans (lower p)
  let δ := η*m/(4*(W+m))
  have dp : 0 < δ := div_pos (mul_pos hη hm) (by positivity)
  let A := 1+4*Real.log C/(m*η)
  have Ap : 0 < A := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hC.le)) (by positivity))
  refine ⟨δ * Real.log 2,Real.exp A,mul_pos dp hm,Real.one_lt_exp_iff.mpr Ap,?_⟩
  intro L hL a u unz lo hi separation n
  have large := (Real.one_lt_exp_iff.mpr Ap).trans_le hL
  have hlog : A ≤ Real.log L := by
    simpa using Real.log_le_log (Real.exp_pos A) hL
  have lp : 0 < Real.log L := Real.log_pos large
  have area : Real.log C / Real.log L ≤ m*η/4 := by
    have e : 4*Real.log C/(m*η) ≤ Real.log L := by dsimp [A] at hlog; linarith
    have e' := (div_le_iff₀ (mul_pos hm hη)).mp e
    apply (div_le_iff₀ lp).mpr
    nlinarith only [e']
  let pnt (f : S →₀ ℕ) (p : S) := (f p : ℝ)/Real.log L
  let total := ∑ p : S, w p*(u p : ℝ)
  have totalPos : 0 < total := by
    have ex : ∃ p : S, u p ≠ 0 := by
      by_contra no
      push Not at no
      exact unz (Finsupp.ext no)
    obtain ⟨p,hp⟩ := ex
    exact (mul_pos (hm.trans_le (lower p)) (by exact_mod_cast Nat.pos_of_ne_zero hp)).trans_le
      (single_le_sum (fun q _ => mul_nonneg (hm.le.trans (lower q)) (Nat.cast_nonneg _)) (mem_univ p))
  let direction (p : S) := (u p : ℝ)/total
  have v0 (p : S) : 0 ≤ direction p := div_nonneg (Nat.cast_nonneg _) totalPos.le
  have v1 : ∑ p : S,w p*direction p = 1 := by
    simpa only [direction,← mul_div_assoc,← sum_div] using div_self totalPos.ne'
  have pntWeight : ∀ f, (∑ p : S,w p*pnt f p) = Real.log (index S f)/Real.log L := by
    intro f
    simp only [pnt,← mul_div_assoc,← sum_div]
    rw [logarithmicBandIndex hs f]
  have lo' : 1 ≤ ∑ p : S, w p * pnt a p := by
    rw [pntWeight]
    exact (le_div_iff₀ lp).mpr (by simpa using Real.log_le_log (zero_lt_one.trans large) lo)
  have hi' : (∑ p : S, w p*pnt a p)-1 ≤ m*η/4 := by
    rw [pntWeight]
    have e := Real.log_le_log (by exact_mod_cast indexPos hs a) hi
    rw [Real.log_mul (zero_lt_one.trans hC).ne' (zero_lt_one.trans large).ne'] at e
    calc
      _ = (Real.log (index S a)-Real.log L)/Real.log L := by field_simp
      _ ≤ Real.log C/Real.log L := div_le_div_of_nonneg_right (by linarith) lp.le
      _ ≤ _ := area
  have ray : pnt (n • u) = ((n:ℝ)*total/Real.log L) • direction := by
    funext p
    simp only [pnt,direction,Pi.smul_apply,smul_eq_mul,Finsupp.nsmul_apply,Nat.cast_mul]
    field_simp
  have far := windowAwayFromRay w W m η hm lower hW le_rfl hη direction (pnt a) v0 v1
    (by rwa [abs_of_nonneg (sub_nonneg.mpr lo')]) separation ((n:ℝ)*total/Real.log L)
  rw [← ray] at far
  exact bandHeightFromLogSeparation S hs a (n • u) L δ large dp far

end ArticleI.Manuscript
