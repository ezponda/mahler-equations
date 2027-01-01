import RaySynchronizedScales

/-! A bounded-error monotone scalar schedule preserving every rational
relation among its rates. This supplies the lattice condition in
Definition 7.4 of Adamczewski--Faverjon for the scalar ray systems. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

private theorem ratesInIntegerDirections {I : Type} [Fintype I] (θ : I → ℝ) :
    ∃ (J : Type) (_ : Fintype J) (d : I → J → ℤ) (γ : J → ℝ),
      (∀ i, θ i = ∑ j, (d i j : ℝ) * γ j) ∧
      ∀ a : I → ℚ, (∑ i, (a i : ℝ) * θ i) = 0 →
        ∀ j, (∑ i, a i * (d i j : ℚ)) = 0 := by
  classical
  let V := Submodule.span ℚ (Set.range θ)
  let _ : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range θ)
  let J := Fin (Module.finrank ℚ V)
  let B : Module.Basis J ℚ V := Module.finBasis ℚ V
  let x (i : I) : V := ⟨θ i, Submodule.subset_span (Set.mem_range_self i)⟩
  let c (i : I) (j : J) := B.repr (x i) j
  let N := ∏ ij : I × J, (c ij.1 ij.2).den
  have Np : 0 < N := prod_pos fun ij _ => (c ij.1 ij.2).pos
  have Nq : (N : ℚ) ≠ 0 := by exact_mod_cast Np.ne'
  have scaled (i : I) (j : J) : ∃ t : ℤ, (t : ℚ) = (N : ℚ) * c i j := by
    obtain ⟨k, hk⟩ := dvd_prod_of_mem (fun ij : I × J => (c ij.1 ij.2).den)
      (mem_univ (i, j))
    refine ⟨(k : ℤ) * (c i j).num, ?_⟩
    have ne : ((c i j).den : ℚ) ≠ 0 := by exact_mod_cast (c i j).pos.ne'
    change _ = (N : ℚ) * c i j
    calc
      _ = (k : ℚ) * (c i j).num := by push_cast; rfl
      _ = (((c i j).den : ℚ) * k) * ((c i j).num / (c i j).den) := by field_simp
      _ = _ := by rw [← Nat.cast_mul, ← hk, Rat.num_div_den]
  choose d hd using scaled
  refine ⟨J, inferInstance, d, fun j => (B j : ℝ) / N, ?_, ?_⟩
  · intro i
    have eq := congrArg (fun v : V => (v : ℝ)) (B.sum_repr (x i))
    have eval : (∑ j, (c i j : ℝ) * (B j : ℝ)) = θ i := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Rat.smul_def] using eq
    rw [← eval]
    apply sum_congr rfl
    intro j _
    have cast : (d i j : ℝ) = (N : ℝ) * (c i j : ℝ) := by exact_mod_cast hd i j
    have Nreal : (N : ℝ) ≠ 0 := by exact_mod_cast Np.ne'
    rw [cast]
    field_simp
  · intro a h j
    have zero : ∑ i, a i • x i = 0 := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, Rat.smul_def, x] using h
    have read := congrArg (fun v : V => B.repr v j) zero
    have vanish : ∑ i, a i * c i j = 0 := by
      simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply] using read
    calc
      _ = (N : ℚ) * ∑ i, a i * c i j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        rw [hd]
        ring
      _ = 0 := by rw [vanish, mul_zero]

/-- The synchronized depths are positive and monotone, stay within
one bounded error, and preserve every rational linear relation
among the prescribed real rates. -/
theorem rayScheduleOfPositiveRates {I : Type} [Fintype I] (θ : I → ℝ)
    (positive : ∀ i, 0 < θ i) :
    ∃ (k : I → ℕ → ℕ) (E : ℕ),
      (∀ t i, 0 < k i t) ∧ (∀ i, Monotone (k i)) ∧
      (∀ t i, |(k i t : ℝ) - t * θ i| ≤ E) ∧
      ∀ a : I → ℚ, (∑ i, (a i : ℝ) * θ i) = 0 →
        ∀ t, (∑ i, a i * (k i t : ℚ)) = 0 := by
  classical
  obtain ⟨J, _, d, γ, expand, relations⟩ := ratesInIntegerDirections θ
  let M (i : I) : ℝ := ∑ j, |(d i j : ℝ)|
  have Mn (i : I) : 0 ≤ M i := sum_nonneg (fun _ _ => abs_nonneg _)
  let v (s : ℝ) (i : I) : ℤ := ∑ j, d i j * ⌊s * γ j⌋
  have close (s : ℝ) (i : I) : |(v s i : ℝ) - s * θ i| ≤ M i := by
    have read : (v s i : ℝ) - s * θ i =
        ∑ j, (d i j : ℝ) * ((⌊s * γ j⌋ : ℤ) - s * γ j) := by
      unfold v
      push_cast
      rw [expand i, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [read]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => ?_))
    have err : |((⌊s * γ j⌋ : ℤ) : ℝ) - s * γ j| ≤ 1 := by
      have lo := Int.floor_le (s * γ j)
      have hi := Int.lt_floor_add_one (s * γ j)
      rw [abs_of_nonpos (sub_nonpos.mpr lo)]
      linarith
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left err (abs_nonneg (d i j : ℝ))).trans_eq (mul_one _)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun i => (2 * M i + 1) / θ i)).bddAbove
  obtain ⟨A₀, hA₀⟩ := exists_nat_gt B
  let A := A₀ + 1
  have Ap : 0 < A := Nat.succ_pos _
  have gap (i : I) : 2 * M i + 1 < (A : ℝ) * θ i := by
    apply (div_lt_iff₀ (positive i)).mp
    apply ((hB (Set.mem_range_self i)).trans_lt hA₀).trans_le
    exact_mod_cast (show A₀ ≤ A by exact Nat.le_succ _)
  let time (t : ℕ) := A * (t / A + 1)
  have time_bounds (t : ℕ) : t < time t ∧ time t ≤ t + A := by
    have divide := Nat.div_add_mod t A
    have rem := Nat.mod_lt t Ap
    dsimp [time]
    rw [Nat.mul_add, mul_one]
    omega
  have time_min (t : ℕ) : A ≤ time t := by
    change A ≤ A * (t / A + 1)
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  let k (i : I) (t : ℕ) := (v (time t : ℝ) i).toNat
  have vp (t : ℕ) (i : I) : 0 < v (time t : ℝ) i := by
    have lo := (abs_le.mp (close (time t : ℝ) i)).1
    have large : (A : ℝ) * θ i ≤ (time t : ℝ) * θ i :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast time_min t) (positive i).le
    exact_mod_cast (show (0 : ℝ) < (v (time t : ℝ) i : ℤ) by have := gap i; have := Mn i; linarith)
  have read (t : ℕ) (i : I) : (k i t : ℤ) = v (time t : ℝ) i :=
    Int.toNat_of_nonneg (vp t i).le
  have readReal (t : ℕ) (i : I) : (k i t : ℝ) = (v (time t : ℝ) i : ℤ) := by exact_mod_cast read t i
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i => M i + (A : ℝ)*θ i)).bddAbove
  obtain ⟨E, hE⟩ := exists_nat_gt C
  refine ⟨k, E, ?_, ?_, ?_, ?_⟩
  · intro t i
    exact_mod_cast (show (0 : ℤ) < k i t from read t i ▸ vp t i)
  · intro i t s le
    have divle : t / A ≤ s / A := Nat.div_le_div_right le
    by_cases same : t / A = s / A
    · simp [k, time, same]
    · have step : time t + A ≤ time s := by
        dsimp [time]
        rw [← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ (by omega)
      have inc : (time t : ℝ)*θ i + (A : ℝ)*θ i ≤ (time s : ℝ)*θ i := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (positive i).le
        exact_mod_cast step
      have lo := (abs_le.mp (close (time s : ℝ) i)).1
      have hi := (abs_le.mp (close (time t : ℝ) i)).2
      have h := gap i
      exact_mod_cast (show (k i t : ℝ) ≤ k i s by rw [readReal, readReal]; linarith)
  · intro t i
    have lower : (t : ℝ)*θ i ≤ (time t : ℝ)*θ i :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (time_bounds t).1.le) (positive i).le
    have higher : (time t : ℝ)*θ i ≤ (t : ℝ)*θ i + (A : ℝ)*θ i := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (time_bounds t).2) (positive i).le
    obtain ⟨lo, hi⟩ := abs_le.mp (close (time t : ℝ) i)
    have limit := (hC (Set.mem_range_self i)).trans hE.le
    have ag := mul_nonneg (Nat.cast_nonneg A) (positive i).le
    rw [readReal]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro a ha t
    have coeff (i : I) : (k i t : ℚ) = ∑ j, (d i j : ℚ) * (⌊(time t : ℝ)*γ j⌋ : ℤ) := by
      rw [← Int.cast_natCast, read]
      unfold v
      push_cast
      rfl
    simp_rw [coeff, mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, relations a ha, zero_mul, sum_const_zero]

theorem scalarRayLatticeSchedule {I : Type} [Fintype I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i) :
    ∃ (k : I → ℕ → ℕ) (E : ℕ),
      (∀ t i, 0 < k i t) ∧ (∀ i, Monotone (k i)) ∧
      (∀ t i, |(k i t : ℝ) - t / Real.log (q i : ℝ)| ≤ E) ∧
      ∀ a : I → ℚ, (∑ i, (a i : ℝ) / Real.log (q i : ℝ)) = 0 →
        ∀ t, (∑ i, a i * (k i t : ℚ)) = 0 := by
  have positive (i : I) : 0 < 1 / Real.log (q i : ℝ) :=
    div_pos one_pos (Real.log_pos (by exact_mod_cast (show 1 < q i by have := hq i; omega)))
  simpa only [mul_one_div] using rayScheduleOfPositiveRates _ positive

end ArticleI.Manuscript
