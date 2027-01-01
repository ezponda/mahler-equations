import Core.Place180
import Core.Link180
import Core.Lead180
noncomputable section
namespace II180
open Finset Real II109 II112 II111 II105 PowerSeries
open scoped NumberField Classical
variable {E I V : Type} [Field E] [NumberField E] [NormedField V] [CompleteSpace V]
variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] V] [IsUltrametricDist V]

def expense (e S c : ℝ) (a d : ℕ) (H : ℝ) :=
  e*(d*(c*H+1)*log a + (S+d*c*H)) + d*c*log a

set_option maxHeartbeats 900000 in
include p in
theorem finiteGap {d : ℕ} (s : Finset I) (z : I → ℤ) (m : I → ℕ) (f : I → Fin d → PowerSeries E)
    (σ : E →+* V) (x : V) (w a : ℕ) (ρ κ G S c H : ℝ)
    (hρ : 0 ≤ ρ) (hG : 0 ≤ G) (hc : 0 ≤ c) (hs : 0 ≤ S) (ha : 1 ≤ a)
    (hz : ∀ i ∈ s, |(z i:ℝ)| ≤ exp (ρ*G)) (size : (s.card:ℝ) ≤ exp S)
    (h : ∀ T : ℕ, ∀ i ∈ s, ∀ j, Tr T (a^⌈c*log (T+2:ℝ)⌉₊) ((T+2:ℝ)^c) (f i j))
    (hw : coeff w (aux s z m f) ≠ 0) (before : ∀ i < w, coeff i (aux s z m f) = 0)
    (hwlog : log (w+2:ℝ) ≤ H)
    (margin : 3*expense (Module.finrank ℚ E) S c a d H + log 2 <
      (κ-((Module.finrank ℚ E:ℝ)+1)*ρ)*G)
    (hx : ‖x‖ = exp (-κ*G)) : II180.sumValue σ x (aux s z m f) ≠ 0 := by
  let e : ℝ := Module.finrank ℚ E
  let A := expense e S c a d H
  let D := fun n : ℕ => d*(c*log (n+2:ℝ)+1)*log a
  let u := fun n : ℕ => (a^⌈c*log (n+2:ℝ)⌉₊)^d
  let F := aux s z m f
  have int (n : ℕ) : IsIntegral ℤ ((u n:E)*coeff n F) := by
    unfold u F
    rw [Nat.cast_pow]
    exact (shortSum s z m f hz (h n) n le_rfl).1
  have ap : 0 < a := ha
  have pos (n : ℕ) : 0 < u n := by unfold u;positivity
  have ep : 1 ≤ e := by unfold e;exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos)
  have la := log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast ha)
  have lp := log_nonneg (show (1:ℝ) ≤ w+2 by linarith [Nat.cast_nonneg (α:=ℝ) w])
  have hp := lp.trans hwlog
  have en : 0 ≤ e := by linarith
  have an : 0 ≤ A := by unfold A expense;positivity
  have b (n : ℕ) (τ : E →+* ℂ) :
      ‖τ (coeff n (aux s z m f))‖ ≤ exp (ρ*G+(S+d*c*log (n+2:ℝ))) := by
    refine ((shortSum s z m f hz (h n) n le_rfl).2 τ).trans ?_
    rw [Real.rpow_def_of_pos (by positivity : 0 < (n+2:ℝ)),← exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right size (by positivity : 0 ≤ exp (ρ*G) *
      exp ((d:ℝ)*(log (n+2:ℝ)*c)))).trans_eq ?_
    rw [← exp_add,← exp_add]
    congr 1;ring
  have h0 := II180.leading (p:=p) σ _ hw _ (pos w) (int w) (D w) _
    (by unfold u;rw [Nat.cast_pow];exact price a d w c ha hc) (b w)
  have bd : (d:ℝ)*(c*H+1)*log a ≤ A := by
    unfold A expense
    have hu : 0 ≤ (d:ℝ)*(c*H+1)*log a := by positivity
    have hv : 0 ≤ S+(d:ℝ)*c*H := by positivity
    linarith [mul_nonneg (sub_nonneg.mpr ep) hu,mul_nonneg en hv,
      show 0 ≤ (d:ℝ)*c*log a by positivity]
  have sl : (d:ℝ)*c*log a ≤ A := by
    unfold A expense
    exact le_add_of_nonneg_left (by positivity)
  have first : exp (-((e+1-1)*ρ*G) - A) ≤ ‖σ (coeff (0+w) F)‖ := by
    rw [zero_add]
    refine le_trans (exp_le_exp.mpr ?_) h0
    change _ ≤ -(e * (D w + _))
    unfold A expense D
    linarith [mul_le_mul_of_nonneg_left hwlog
      (show 0 ≤ e*d*c*log a by positivity),mul_le_mul_of_nonneg_left hwlog
      (show 0 ≤ e*d*c by positivity),show 0 ≤ (d:ℝ)*c*log a by positivity]
  have tail (n : ℕ) : ‖σ (coeff (n+1+w) F)‖ ≤ exp (ρ*G+A*(1+log ((n:ℝ)+2))) := by
    let i := n+1+w
    have hi := integralBound σ _ (int i)
    rw [map_mul,map_natCast,norm_mul] at hi
    have up : ‖σ (coeff i F)‖ ≤ (u i:ℝ) := by
      calc
        _ ≤ ((u i:ℝ)*‖(u i:V)‖)*‖σ (coeff i F)‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (natLower V (p:=p) _ (pos i))
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) hi
    refine up.trans ?_
    unfold u
    rw [Nat.cast_pow]
    exact (tailPrice a d n w c H A ha hc hwlog bd sl).trans
      (exp_le_exp.mpr (le_add_of_nonneg_left (by positivity)))
  obtain ⟨hsum,hn⟩ := II180.compare_at_scale
    (fun n => σ (coeff (n+w) F)) x (e+1) ρ κ G A (by linarith) hρ hG an margin hx first tail
  let seq := fun i => σ (coeff i F) * x^i
  have eq (n : ℕ) : seq (n+w) = σ (PowerSeries.coeff (n+w) F) * x^n * x^w := by
    simp [seq,pow_add,mul_assoc]
  have sf : Summable seq := (summable_nat_add_iff w).mp (by simp_rw [eq]; exact hsum.mul_right _)
  change (∑' i, seq i) ≠ 0
  rw [← sf.sum_add_tsum_nat_add w,sum_eq_zero (fun i h => by simp [seq,F,before i (mem_range.mp h)]),zero_add]
  simp_rw [eq]
  rw [tsum_mul_right]
  exact mul_ne_zero hn (pow_ne_zero _ (norm_pos_iff.mp (hx.symm ▸ exp_pos _)))
end II180
