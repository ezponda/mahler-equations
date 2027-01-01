import WindowScaleParameters

/-! Common output radius and polynomial costs for the reciprocal
window. -/
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

/-- The window radius can be made arbitrarily large, while every
candidate target tuple has a short prefix and a common Taylor cutoff.
The exponent for comparing the prefix to the radius precedes the
choice of that tuple and of the radius. -/
theorem windowPrefixAtRadius (ρ ω C c : ℝ) (ρp : 0 ≤ ρ) (ωp : 0 < ω)
    (ωone : ω < 1) (ρone : 1+ρ < 2) (Cpos : 0 < C) (cpos : 0 < c) (d : ℕ) :
    ∃ k : ℕ, ∀ N : ℕ, ∀ᶠ L : ℝ in atTop,
      N ≤ ⌊L^ω⌋₊ ∧ ∀ {I : Type} [Fintype I] [Nonempty I] (u Q : I → ℕ),
      Fintype.card I ≤ d → (∀ i, 0 < u i ∧ (u i:ℝ) ≤ c*L^ρ) →
      (∀ i, L ≤ (Q i:ℝ) ∧ (Q i:ℝ) ≤ C*L) →
      let x : ℕ := ∑ i, u i*Q i
      let w := ⌊L^ω⌋₊
      w ≤ x ∧ x ≤ w^k ∧ ((x+w:ℕ):ℝ) ≤ L^2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+ρ)/ω)
  have kpower : 1+ρ < ω*(k:ℝ) := by
    have := (div_lt_iff₀ ωp).mp hk
    simpa only [mul_comm] using this
  let A := (d:ℝ)*c*C
  refine ⟨k,fun N => ?_⟩
  have grow := (tendsto_rpow_atTop ωp).eventually_ge_atTop (max 2 (N:ℝ))
  filter_upwards [grow,windowPowerMargin (A+1) (1+ρ) 2 ρone,
    windowPowerMargin ((2:ℝ)^k*A) (1+ρ) (ω*k) kpower] with L lg cut degreePower
  have lp : 0 < L := zero_lt_one.trans cut.1
  let w := ⌊L^ω⌋₊
  have wN : N ≤ w := (Nat.le_floor_iff (by positivity)).mpr ((le_max_right _ _).trans lg)
  refine ⟨wN,?_⟩
  intro I _ inhabited u Q slots units annuli
  let x := ∑ i, u i*Q i
  have Lw : (w:ℝ) ≤ L := (Nat.floor_le (by positivity)).trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le cut.1.le ωone.le)
  have w₂ : L^ω ≤ 2*(w:ℝ) := by
    have round := Nat.lt_floor_add_one (L^ω)
    have lw : 2 ≤ L^ω := (le_max_left _ _).trans lg
    exact le_of_lt (by linarith)
  have count : (Fintype.card I : ℝ) ≤ d := by exact_mod_cast slots
  have upper : (x:ℝ) ≤ A*L^(1+ρ) := by
    push_cast [x]
    have product (i : I) (hi : i ∈ (univ : Finset I)) :
        (u i:ℝ)*(Q i:ℝ) ≤ c*L^ρ*(C*L) :=
      mul_le_mul (units i).2 (annuli i).2 (Nat.cast_nonneg _) (by positivity)
    calc
      _ ≤ ∑ _i : I, c*L^ρ*(C*L) := sum_le_sum product
      _ = (Fintype.card I : ℝ)*(c*L^ρ*(C*L)) := by simp
      _ ≤ _ := by
        rw [Real.rpow_add lp,Real.rpow_one]
        exact (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq (by unfold A; ring)
  have lower : L ≤ (x:ℝ) := by
    let i := Classical.choice inhabited
    have q0 : (Q i:ℝ) ≤ (u i:ℝ)*(Q i:ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (units i).1)
    have q1 : (u i:ℝ)*(Q i:ℝ) ≤ x := by
      exact_mod_cast (single_le_sum (s := (univ : Finset I)) (f := fun i => u i*Q i)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
    exact (annuli i).1.trans (q0.trans q1)
  have pw : L^(ω*(k:ℝ)) ≤ (2:ℝ)^k*(w:ℝ)^k := by
    rw [Real.rpow_mul lp.le,Real.rpow_natCast,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) w₂ _
  have xw : (x:ℝ) ≤ (w:ℝ)^k := by
    apply le_of_mul_le_mul_left ?_ (show 0 < (2:ℝ)^k by positivity)
    calc
      _ ≤ (2:ℝ)^k*(A*L^(1+ρ)) := mul_le_mul_of_nonneg_left upper (by positivity)
      _ = ((2:ℝ)^k*A)*L^(1+ρ) := by ring
      _ ≤ _ := degreePower.2.le.trans pw
  have small : L ≤ L^(1+ρ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le cut.1.le
      (show (1:ℝ) ≤ 1+ρ by linarith)
  have add : ((x+w:ℕ):ℝ) ≤ L^2 := by
    rw [Nat.cast_add]
    have eq : A*L^(1+ρ)+L^(1+ρ) = (A+1)*L^(1+ρ) := by ring
    have eq2 : L^(2:ℝ) = L^(2:ℕ) := by simpa only [Nat.cast_ofNat] using Real.rpow_natCast L 2
    exact (add_le_add upper (Lw.trans small)).trans (eq.trans_le (cut.2.le.trans_eq eq2))
  exact ⟨by exact_mod_cast Lw.trans lower,by exact_mod_cast xw,add⟩

end ArticleI.Manuscript
