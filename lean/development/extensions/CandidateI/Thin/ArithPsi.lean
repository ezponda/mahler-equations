import CandidateI.Thin.ArithL1

/-!
# The coefficients of `Ψ(P) = Q P(α, Y - τ(α))`, `Q = a_α^H Q_τ^{2d}`

Printed (truncation step of Lemma `thintransfer`, as in the proof of Lemma `transfer`): with
`Q_τ τ` integral of house `≤ h`, `Q = a_α^H Q_τ^{2d}` clears `α^j (Y - τ)^{(ν, μ)}` for
`j ≤ H` and `|ν| + |μ| ≤ 2d`, and the cleared coefficients have houses
`≤ e^{c_α H} (Q_τ + h)^{2d}`.

* `transMono_clear`: `Q_τ^k (Y - τ)^{(ν, μ)} = Π (Q_τ Y - Q_τ τ)`, `k = |ν| + |μ|`.
* `psi_term`: one column: integral coefficients, `l1 ≤ e^{c_α H} |v| A^{2d}`
  (`A ≥ Q_τ + house(Q_τ τ)`).
* `psi_bound`: `Ψ(v)` for `N` columns with `|v_i| ≤ V`: integral coefficients,
  `l1 ≤ N e^{c_α H} V A^{2d}`.
-/

set_option autoImplicit false
open Real Finset NumberField Module
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section
open scoped Classical

variable {E : Type*} [Field E] [NumberField E] {s r d : ℕ}

omit [NumberField E] in
theorem transMono_clear (τy : Fin s → E) (τf : Fin r → E) (Qt : ℕ) (ν : Sym (Option (Fin s)) d)
    (μ : Expo r d) :
    MvPolynomial.C ((Qt : E) ^ (Multiset.card ((ν : Multiset (Option (Fin s))).filterMap id) +
        ∑ ρ, (μ.1 ρ : ℕ))) * transMono τy τf ν μ =
      (((ν : Multiset (Option (Fin s))).filterMap id).map fun σ =>
          MvPolynomial.C (Qt : E) * MvPolynomial.X (Sum.inl σ) -
            MvPolynomial.C ((Qt : E) * τy σ)).prod *
        ∏ ρ, (MvPolynomial.C (Qt : E) * MvPolynomial.X (Sum.inr ρ) -
          MvPolynomial.C ((Qt : E) * τf ρ)) ^ (μ.1 ρ : ℕ) := by
  unfold transMono
  have e1 : ∀ (i : Fin s ⊕ Fin r) (t : E),
      MvPolynomial.C (Qt : E) * MvPolynomial.X i - MvPolynomial.C ((Qt : E) * t) =
        MvPolynomial.C (Qt : E) * (MvPolynomial.X i - MvPolynomial.C t) := by
    intro i t
    rw [map_mul, mul_sub]
  simp only [e1]
  simp only [mul_pow, Multiset.prod_map_mul, Finset.prod_mul_distrib, Multiset.map_const',
    Multiset.prod_replicate, Finset.prod_pow_eq_pow_sum, pow_add, map_mul, map_pow]
  ring

theorem psi_term (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    (τy : Fin s → E) (τf : Fin r → E) {Qt : ℕ} {A : ℝ} (hQtA : (Qt : ℝ) ≤ A)
    (hyi : ∀ σ, IsIntegral ℤ ((Qt : E) * τy σ)) (hfi : ∀ ρ, IsIntegral ℤ ((Qt : E) * τf ρ))
    (hyA : ∀ σ, (Qt : ℝ) + house ((Qt : E) * τy σ) ≤ A)
    (hfA : ∀ ρ, (Qt : ℝ) + house ((Qt : E) * τf ρ) ≤ A) (hA : 1 ≤ A)
    {H j : ℕ} (hj : j ≤ H) (ν : Sym (Option (Fin s)) d) (μ : Expo r d) (v : ℤ) :
    IntC (MvPolynomial.C (((aα ^ H * Qt ^ (2 * d) : ℕ) : E) * (v : E) * α ^ j) *
        transMono τy τf ν μ) ∧
      l1 (MvPolynomial.C (((aα ^ H * Qt ^ (2 * d) : ℕ) : E) * (v : E) * α ^ j) *
        transMono τy τf ν μ) ≤ exp (calpha aα α * H) * |(v : ℝ)| * A ^ (2 * d) := by
  set k₁ := Multiset.card ((ν : Multiset (Option (Fin s))).filterMap id) with hk₁
  set k₂ := ∑ ρ, (μ.1 ρ : ℕ) with hk₂
  have hk₁d : k₁ ≤ d := (card_filterMap_le _ _).trans_eq ν.2
  have hk₂d : k₂ ≤ d := μ.2
  set c' : E := ((aα ^ H * Qt ^ (2 * d - (k₁ + k₂)) : ℕ) : E) * (v : E) * α ^ j with hc'
  set TQ := (((ν : Multiset (Option (Fin s))).filterMap id).map fun σ =>
          MvPolynomial.C (Qt : E) * MvPolynomial.X (Sum.inl σ) -
            MvPolynomial.C ((Qt : E) * τy σ)).prod *
        ∏ ρ, (MvPolynomial.C (Qt : E) * MvPolynomial.X (Sum.inr ρ) -
          MvPolynomial.C ((Qt : E) * τf ρ)) ^ (μ.1 ρ : ℕ) with hTQ
  have key : MvPolynomial.C (((aα ^ H * Qt ^ (2 * d) : ℕ) : E) * (v : E) * α ^ j) *
      transMono τy τf ν μ = MvPolynomial.C c' * TQ := by
    rw [hTQ, ← transMono_clear, ← mul_assoc, ← map_mul, hc']
    congr 2
    have h2 : 2 * d = (2 * d - (k₁ + k₂)) + (k₁ + k₂) := by omega
    conv_lhs => rw [h2]
    push_cast
    ring
  rw [key]
  have hfacty : ∀ σ, IntC (MvPolynomial.C (Qt : E) * MvPolynomial.X (Sum.inl σ) -
      MvPolynomial.C ((Qt : E) * τy σ) : MvPolynomial (Fin s ⊕ Fin r) E) := fun σ =>
    IntC_sub (IntC_mul (IntC_C (isIntegral_natCast _)) (IntC_X _)) (IntC_C (hyi σ))
  have hfactf : ∀ ρ, IntC (MvPolynomial.C (Qt : E) * MvPolynomial.X (Sum.inr ρ) -
      MvPolynomial.C ((Qt : E) * τf ρ) : MvPolynomial (Fin s ⊕ Fin r) E) := fun ρ =>
    IntC_sub (IntC_mul (IntC_C (isIntegral_natCast _)) (IntC_X _)) (IntC_C (hfi ρ))
  have hl1 : ∀ (i : Fin s ⊕ Fin r) (t : E), (Qt : ℝ) + house ((Qt : E) * t) ≤ A →
      l1 (MvPolynomial.C (Qt : E) * MvPolynomial.X i - MvPolynomial.C ((Qt : E) * t) :
        MvPolynomial (Fin s ⊕ Fin r) E) ≤ A := by
    intro i t ht
    refine (l1_sub _ _).trans ?_
    have h1 : l1 (MvPolynomial.C (Qt : E) * MvPolynomial.X i :
        MvPolynomial (Fin s ⊕ Fin r) E) ≤ Qt := by
      refine (l1_mul _ _).trans ?_
      have := l1_C_le (σ := Fin s ⊕ Fin r) (Qt : E)
      rw [house_natCast'] at this
      calc l1 (MvPolynomial.C (Qt : E) : MvPolynomial (Fin s ⊕ Fin r) E) *
            l1 (MvPolynomial.X i : MvPolynomial (Fin s ⊕ Fin r) E) ≤ (Qt : ℝ) * 1 :=
            mul_le_mul this (l1_X_le i) (l1_nonneg _) (Nat.cast_nonneg _)
        _ = Qt := mul_one _
    linarith [l1_C_le (σ := Fin s ⊕ Fin r) ((Qt : E) * t)]
  have hc'int : IsIntegral ℤ c' := by
    have e2 : c' = (aα : E) ^ (H - j) * ((aα : E) * α) ^ j * (v : E) *
        (Qt : E) ^ (2 * d - (k₁ + k₂)) := by
      rw [hc', mul_pow]
      have h3 : (aα : E) ^ H = (aα : E) ^ (H - j) * (aα : E) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      push_cast
      rw [h3]
      ring
    rw [e2]
    exact (((isIntegral_natCast _).pow _).mul (hint.pow _)).mul (isIntegral_intCast _) |>.mul
      ((isIntegral_natCast _).pow _)
  refine ⟨IntC_mul (IntC_C hc'int) (IntC_mul (IntC_mprod _ hfacty)
    (IntC_fprod _ fun ρ => IntC_pow (hfactf ρ) _)), ?_⟩
  have hTQ : l1 TQ ≤ A ^ k₁ * A ^ k₂ :=
    (l1_mul _ _).trans (mul_le_mul
      (l1_mprod_le _ _ (fun σ => hl1 (Sum.inl σ) (τy σ) (hyA σ)) hA)
      (l1_fprod_pow_le _ _ _ (fun ρ => hl1 (Sum.inr ρ) (τf ρ) (hfA ρ)) hA)
      (l1_nonneg _) (by positivity))
  set m := 2 * d - (k₁ + k₂) with hm
  have hA0 : 0 ≤ A := by linarith
  have haH : (aα : ℝ) ^ H * house α ^ j ≤ exp (calpha aα α * H) := by
    have ha0 : (0 : ℝ) < aα := by exact_mod_cast haα
    have h1 : (aα : ℝ) ^ H = exp (Real.log aα) ^ H := by rw [exp_log ha0]
    have h2 := pow_house_le α hj
    have h3 : exp (calpha aα α * H) =
        exp (Real.log aα) ^ H * exp (max 0 (Real.log (house α))) ^ H := by
      rw [calpha, add_mul, exp_add, mul_comm (Real.log aα), mul_comm (max 0 _),
        Real.exp_nat_mul, Real.exp_nat_mul]
    rw [h1, h3]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hhc : house c' ≤ exp (calpha aα α * H) * |(v : ℝ)| * A ^ m := by
    rw [hc']
    calc house (((aα ^ H * Qt ^ m : ℕ) : E) * (v : E) * α ^ j)
        ≤ house (((aα ^ H * Qt ^ m : ℕ) : E) * (v : E)) * house (α ^ j) := house_mul_le _ _
      _ ≤ (house ((aα ^ H * Qt ^ m : ℕ) : E) * house ((v : E))) * house α ^ j :=
          mul_le_mul (house_mul_le _ _) (house_pow _ _).le (house_nonneg _)
            (mul_nonneg (house_nonneg _) (house_nonneg _))
      _ = ((aα : ℝ) ^ H * house α ^ j) * (Qt : ℝ) ^ m * |(v : ℝ)| := by
          rw [house_natCast', house_intCast]
          push_cast
          ring
      _ ≤ exp (calpha aα α * H) * A ^ m * |(v : ℝ)| := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul haH
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hQtA _) (by positivity) (by positivity))
            (abs_nonneg _)
      _ = _ := by ring
  have hpow : A ^ m * (A ^ k₁ * A ^ k₂) = A ^ (2 * d) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc l1 (MvPolynomial.C c' * TQ) ≤ l1 (MvPolynomial.C c' : MvPolynomial (Fin s ⊕ Fin r) E) *
        l1 TQ := l1_mul _ _
    _ ≤ (exp (calpha aα α * H) * |(v : ℝ)| * A ^ m) * (A ^ k₁ * A ^ k₂) :=
        mul_le_mul ((l1_C_le c').trans hhc) hTQ (l1_nonneg _) (by positivity)
    _ = exp (calpha aα α * H) * |(v : ℝ)| * (A ^ m * (A ^ k₁ * A ^ k₂)) := by ring
    _ = _ := by rw [hpow]

/-- **`Ψ(v)` for `N` columns.** -/
theorem psi_bound (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    (τy : Fin s → E) (τf : Fin r → E) {Qt : ℕ} {A : ℝ} (hQtA : (Qt : ℝ) ≤ A)
    (hyi : ∀ σ, IsIntegral ℤ ((Qt : E) * τy σ)) (hfi : ∀ ρ, IsIntegral ℤ ((Qt : E) * τf ρ))
    (hyA : ∀ σ, (Qt : ℝ) + house ((Qt : E) * τy σ) ≤ A)
    (hfA : ∀ ρ, (Qt : ℝ) + house ((Qt : E) * τf ρ) ≤ A) (hA : 1 ≤ A) {H N : ℕ}
    (j : Fin N → ℕ) (hj : ∀ i, j i ≤ H) (ν : Fin N → Sym (Option (Fin s)) d)
    (μ : Fin N → Expo r d) (v : Fin N → ℤ) {V : ℝ} (hv : ∀ i, |(v i : ℝ)| ≤ V) :
    IntC (psiMap (aα ^ H * Qt ^ (2 * d)) α τy τf j ν μ v) ∧
      l1 (psiMap (aα ^ H * Qt ^ (2 * d)) α τy τf j ν μ v) ≤
        N * (exp (calpha aα α * H) * V * A ^ (2 * d)) := by
  have e : psiMap (aα ^ H * Qt ^ (2 * d)) α τy τf j ν μ v =
      ∑ i, MvPolynomial.C (((aα ^ H * Qt ^ (2 * d) : ℕ) : E) * (v i : E) * α ^ j i) *
        transMono τy τf (ν i) (μ i) := rfl
  rw [e]
  have ht := fun i => psi_term α haα hint τy τf hQtA hyi hfi hyA hfA hA (hj i) (ν i) (μ i) (v i)
  refine ⟨IntC_sum _ fun i _ => (ht i).1, ?_⟩
  refine (l1_sum _ _).trans ?_
  calc ∑ i, l1 (MvPolynomial.C (((aα ^ H * Qt ^ (2 * d) : ℕ) : E) * (v i : E) * α ^ j i) *
        transMono τy τf (ν i) (μ i))
      ≤ ∑ _i : Fin N, exp (calpha aα α * H) * V * A ^ (2 * d) := by
        refine sum_le_sum fun i _ => (ht i).2.trans ?_
        have hA0 : 0 ≤ A := by linarith
        gcongr
        exact hv i
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end CandidateI.Thin.Arith
