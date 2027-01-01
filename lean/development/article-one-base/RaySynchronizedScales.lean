import RayExponentSeparation

/-! Synchronized scalar dilations in the setting of §6.2 of
Adamczewski--Faverjon. The common integer scale works at every index. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped BigOperators Topology

noncomputable def synchronizedRayDepth (q t : ℕ) : ℕ :=
  ⌊(t : ℝ) / Real.log (q : ℝ)⌋₊

theorem synchronizedRayDepth_error {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    (synchronizedRayDepth q t : ℝ) ≤ t / Real.log (q : ℝ) ∧
      (t : ℝ) / Real.log (q : ℝ) < synchronizedRayDepth q t + 1 := by
  have positive : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  exact ⟨Nat.floor_le (div_nonneg (Nat.cast_nonneg _) positive.le), Nat.lt_floor_add_one _⟩

theorem synchronizedRayDepth_tendsto {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (synchronizedRayDepth q) atTop atTop := by
  have positive : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))
    ((N : ℝ) * Real.log (q : ℝ))] with t large
  exact Nat.le_floor ((le_div_iff₀ positive).mpr large)

/-- The arithmetic phase may have any bounded error. Its depths
tend to infinity and its exponents share a common integer scale. -/
theorem rayCommonScaleOfBoundedDepthError {I : Type} [Fintype I] [Nonempty I]
    (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) (k : I → ℕ → ℕ) (E : ℕ)
    (error : ∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) :
    (∀ i, Tendsto (k i) atTop atTop) ∧
      ∃ (C : ℕ) (u : ℕ → ℕ), 1 ≤ C ∧ Tendsto u atTop atTop ∧
        ∀ t i, u t ≤ q i ^ k i t ∧ q i ^ k i t ≤ C * u t := by
  classical
  have logpos (i : I) : 0 < Real.log (q i : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q i by have := hq i; omega))
  have depths (i : I) : Tendsto (k i) atTop atTop := by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))
      (((N : ℝ) + E) * Real.log (q i : ℝ))] with t large
    have low := (le_div_iff₀ (logpos i)).mpr large
    have near := (abs_le.mp (error t i)).1
    have : (N : ℝ) ≤ k i t := by linarith
    exact_mod_cast this
  let Q := (univ : Finset I).sup q
  let u (t : ℕ) := (univ : Finset I).inf' univ_nonempty (fun i => q i ^ k i t)
  have read (t : ℕ) (i : I) : u t ≤ q i ^ k i t := inf'_le _ (mem_univ i)
  have large (i : I) : Tendsto (fun t => q i ^ k i t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < q i by have := hq i; omega)).comp (depths i)
  have boundQ (i : I) : q i ≤ Q := le_sup (mem_univ i)
  have Qp : 1 ≤ Q := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (le_trans (by decide : 1 ≤ 2) (hq i)).trans (boundQ i)
  have expPower (i : I) (n : ℕ) :
      Real.exp ((n : ℝ) * Real.log (q i : ℝ)) = (q i : ℝ)^n := by
    rw [← Real.log_pow, Real.exp_log (pow_pos (by exact_mod_cast
      (show 0 < q i by have := hq i; omega)) _)]
  have scale (t : ℕ) (i : I) :
      Real.exp t ≤ (q i : ℝ)^k i t * (Q : ℝ)^E ∧
        (q i : ℝ)^k i t ≤ Real.exp t * (Q : ℝ)^E := by
    have l := logpos i
    obtain ⟨lo, hi⟩ := abs_le.mp (error t i)
    have tlo : (t : ℝ) ≤ ((k i t : ℝ) + E) * Real.log (q i : ℝ) :=
      (div_le_iff₀ l).mp (by linarith)
    have thi : ((k i t : ℝ) - E) * Real.log (q i : ℝ) ≤ t :=
      (le_div_iff₀ l).mp (by linarith)
    have larger : (q i : ℝ)^E ≤ (Q : ℝ)^E :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast boundQ i) _
    constructor
    · calc
        _ ≤ Real.exp (((k i t : ℝ) + E) * Real.log (q i : ℝ)) := Real.exp_le_exp.mpr tlo
        _ = (q i : ℝ)^k i t * (q i : ℝ)^E := by rw [add_mul, Real.exp_add, expPower, expPower]
        _ ≤ _ := mul_le_mul_of_nonneg_left larger (by positivity)
    · calc
        _ = Real.exp ((k i t : ℝ) * Real.log (q i : ℝ)) := (expPower i _).symm
        _ ≤ Real.exp (t + (E : ℝ) * Real.log (q i : ℝ)) :=
          Real.exp_le_exp.mpr (by rw [sub_mul] at thi; linarith)
        _ = Real.exp t * (q i : ℝ)^E := by rw [Real.exp_add, expPower]
        _ ≤ _ := mul_le_mul_of_nonneg_left larger (Real.exp_pos _).le
  refine ⟨depths, Q^(E+E), u, one_le_pow₀ Qp, ?_, fun t i => ⟨read t i, ?_⟩⟩
  · apply tendsto_atTop.mpr
    intro N
    filter_upwards [eventually_all.mpr fun i => tendsto_atTop.mp (large i) N] with t above
    exact le_inf' _ _ (fun j _ => above j)
  · obtain ⟨j, _, hj⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset I).Nonempty)
      (fun j => q j ^ k j t)
    have cap : (q i : ℝ)^k i t ≤ (Q : ℝ)^(E+E) * (u t : ℝ) := by
      calc
        _ ≤ Real.exp t * (Q : ℝ)^E := (scale t i).2
        _ ≤ ((q j : ℝ)^k j t * (Q : ℝ)^E) * (Q : ℝ)^E :=
          mul_le_mul_of_nonneg_right (scale t j).1 (by positivity)
        _ = _ := by
          rw [show (q j : ℝ)^k j t = (u t : ℝ) by exact_mod_cast hj.symm,
            pow_add]
          ring
    exact_mod_cast cap

/-- All the exponents at the floor schedule share a common scale. -/
theorem synchronizedRayCommonScale {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ)
    (hq : ∀ i, 2 ≤ q i) :
    ∃ (C : ℕ) (u : ℕ → ℕ), 1 ≤ C ∧ Tendsto u atTop atTop ∧
      ∀ t i, u t ≤ q i ^ synchronizedRayDepth (q i) t ∧
        q i ^ synchronizedRayDepth (q i) t ≤ C * u t := by
  refine (rayCommonScaleOfBoundedDepthError q hq (fun i => synchronizedRayDepth (q i)) 1 ?_).2
  intro t i
  obtain ⟨lo, hi⟩ := synchronizedRayDepth_error (hq i) t
  apply abs_le.mpr
  push_cast
  constructor <;> linarith

end ArticleI.Manuscript
