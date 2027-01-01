import Core.Main109
import Mathlib.NumberTheory.NumberField.House
import Core.MahlerII.Reuse.Dominance
noncomputable section
namespace II109
open NumberField Real Finset II105
open scoped NumberField Classical
variable {E : Type} [Field E] [NumberField E]
theorem leading (σ : E →+* ℂ) (c : E) (hc : c ≠ 0) (a : ℕ) (ha : 0 < a)
    (hi : IsIntegral ℤ ((a:E)*c)) (D B : ℝ) (hd : (a:ℝ) ≤ exp D)
    (hb : ∀ τ : E →+* ℂ, ‖τ c‖ ≤ exp B) :
    exp (-((Module.finrank ℚ E:ℝ)*D + (Module.finrank ℚ E - 1:ℝ)*B)) ≤ ‖σ c‖ := by
  let z : 𝓞 E := ⟨(a:E)*c,hi⟩
  have hz : z ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mp
    (mul_ne_zero (Nat.cast_ne_zero.mpr ha.ne') hc)
  have low : 1 ≤ ‖Algebra.norm ℚ (z:E)‖ := by
    rw [← Algebra.coe_norm_int,← Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast]
    exact_mod_cast Int.one_le_abs ((Algebra.norm_ne_zero_iff (R:=ℤ)).mpr hz)
  have h : 1 ≤ ‖σ (z:E)‖ * house (z:E) ^ (Module.finrank ℚ E - 1) :=
    low.trans (norm_norm_le_norm_mul_house_pow _ _)
  have hh : house c ≤ exp B := (pi_norm_le_iff_of_nonneg (exp_pos B).le).mpr fun τ => hb τ
  change 1 ≤ ‖σ ((a:E)*c)‖ * house ((a:E)*c) ^ (Module.finrank ℚ E - 1) at h
  rw [map_mul,norm_mul,map_natCast,Complex.norm_natCast,house_nat_mul] at h
  have u : 1 ≤ (exp D * ‖σ c‖) * (exp D * exp B) ^ (Module.finrank ℚ E - 1) := by
    refine h.trans ?_
    have := house_nonneg c
    gcongr
  rw [← exp_add,← exp_nat_mul,mul_right_comm,← exp_add] at u
  rw [Nat.cast_sub (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos),Nat.cast_one] at u
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  rw [mul_comm] at u
  convert u using 3
  ring

theorem nonzero (σ : E →+* ℂ) (F : PowerSeries E) (x : ℂ) (w : ℕ)
    (hw : PowerSeries.coeff w F ≠ 0) (before : ∀ i < w, PowerSeries.coeff i F = 0)
    (a : ℕ) (ha : 0 < a) (hi : IsIntegral ℤ ((a:E)*PowerSeries.coeff w F))
    (ρ κ G A D B : ℝ) (hρ : 0 ≤ ρ) (hG : 0 ≤ G) (hA : 0 ≤ A)
    (margin : 3*A+log 2 < (κ-(Module.finrank ℚ E:ℝ)*ρ)*G)
    (hx : ‖x‖ = exp (-κ*G)) (hd : (a:ℝ) ≤ exp D)
    (hb : ∀ τ : E →+* ℂ, ‖τ (PowerSeries.coeff w F)‖ ≤ exp (ρ*G+B))
    (loss : (Module.finrank ℚ E:ℝ)*D + (Module.finrank ℚ E - 1:ℝ)*B ≤ A)
    (tail : ∀ n : ℕ, ‖σ (PowerSeries.coeff (n+1+w) F)‖ ≤ exp (ρ*G+A*(1+log ((n:ℝ)+2)))) :
    sumValue σ x F ≠ 0 := by
  have h0 := leading σ _ hw a ha hi D _ hd hb
  have e : (1:ℝ) ≤ Module.finrank ℚ E := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos)
  obtain ⟨hs,hn⟩ := ArticleII.Dominance.compare_at_scale
    (fun n => σ (PowerSeries.coeff (n+w) F)) x _ ρ κ G A e hρ hG hA margin hx
    (by rw [zero_add];exact le_trans (exp_le_exp.mpr (by linarith)) h0) tail
  let f := fun i => σ (PowerSeries.coeff i F) * x^i
  have eq (n : ℕ) : f (n+w) = σ (PowerSeries.coeff (n+w) F) * x^n * x^w := by
    simp [f,pow_add,mul_assoc]
  have sf : Summable f := (summable_nat_add_iff w).mp (by simp_rw [eq]; exact hs.mul_right _)
  change (∑' i, f i) ≠ 0
  rw [← sf.sum_add_tsum_nat_add w,sum_eq_zero (fun i h => by simp [f,before i (mem_range.mp h)]),zero_add]
  simp_rw [eq]
  rw [tsum_mul_right]
  exact mul_ne_zero hn (pow_ne_zero _ (norm_pos_iff.mp (hx.symm ▸ exp_pos _)))
