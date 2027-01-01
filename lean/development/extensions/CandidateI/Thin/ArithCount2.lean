import CandidateI.Thin.ArithEvalPlace
import CandidateI.Thin.ArithCount

/-!
# Lemma `thintransfer` (Article I-R9): the auxiliary polynomial, concretely

Printed (proof of Lemma `thintransfer`, "The auxiliary polynomial"): `P(z, Y)` ranges over the
polynomials supported on `R_d` columns with independent observations, with integer coefficients
in `[0, e^{ρG}]`; Lemma `shortmultiple` with `Ψ(P) = Q P(α, Y - τ(α))` gives a nonzero `P` with
coefficients `≤ e^{ρG}` and a cofactor `V` with `Q P(α, Y - τ(α)) = R_0(Y) V(Y)`.

* `shortMultiple_cof`: the stable `I4Contacto.shortMultiple` with the cofactor kept
  (`ψ v = R (V z₁ - V z₂)`, the difference of two box elements; same proof).
* `psiMap`: `Ψ(v) = Q Σ_i v_i α^{j_i} Π_{σ ∈ ν_i} (Y_σ - τ_σ) Π_ρ (Y_ρ - τ_ρ)^{μ_i(ρ)}` in
  `E[Y]`, `Y = (Y_σ)_{σ < s} ⊔ (Y_ρ)_{ρ < r}`; `eval_psiMap`: its value at `ξ` is
  `Q Σ_i v_i colVal(φ α, ξ - τ)`.
* `ob_sum_ne_zero`: `ob(Σ_i v_i col_i) ≠ 0` for `v ≠ 0` when the observations of the columns
  are linearly independent (printed "their observations are independent and `P ≠ 0`, so
  `ob(U) ≠ 0`").
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section

/-- **Short multiples with the cofactor** (the stable proof of `I4Contacto.shortMultiple`). -/
theorem shortMultiple_cof {T : Type*} [CommRing T] [IsDomain T] [DecidableEq T]
    {N m a b : ℕ} (R : T) (nz : R ≠ 0) (ψ : (Fin N → ℤ) →+ T)
    (V : (Fin m → Fin (b + 1)) → T) (inj : Function.Injective V)
    {A B C : ℝ} (la : A ≤ Real.log (a + 1 : ℝ)) (lb : B ≤ Real.log (b + 1 : ℝ))
    (big : C < N * A + m * B)
    (small : Real.log ((univ.image (fun z : (Fin N → Fin (a + 1)) × (Fin m → Fin (b + 1)) =>
      ψ (I4Contacto.boxVec N a z.1) - R * V z.2)).card : ℝ) ≤ C) :
    ∃ v : Fin N → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ (a : ℤ)) ∧
      ∃ z₁ z₂ : Fin m → Fin (b + 1), ψ v = R * (V z₁ - V z₂) := by
  let f := fun z : (Fin N → Fin (a + 1)) × (Fin m → Fin (b + 1)) =>
    ψ (I4Contacto.boxVec N a z.1) - R * V z.2
  have coll : ¬ Function.Injective f := by
    intro hi
    change Real.log ((univ.image f).card : ℝ) ≤ C at small
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fun] at small
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at small
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at small
    exact big.not_ge ((add_le_add (mul_le_mul_of_nonneg_left la (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg m))).trans small)
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨⟨x, y⟩, ⟨u, v⟩, eq, ne⟩ := coll
  change ψ (I4Contacto.boxVec N a x) - R * V y = ψ (I4Contacto.boxVec N a u) - R * V v at eq
  refine ⟨I4Contacto.boxVec N a x - I4Contacto.boxVec N a u, ?_, ?_, y, v, ?_⟩
  · intro h
    have e := sub_eq_zero.mp h
    rw [e] at eq
    have ey := inj (mul_left_cancel₀ nz (sub_right_injective eq))
    have ex : x = u := by
      funext i
      apply Fin.ext
      exact_mod_cast (show ((x i).val : ℤ) = (u i).val from congrFun e i)
    exact ne (by rw [ex, ey])
  · intro i
    change |((x i).val : ℤ) - (u i).val| ≤ (a : ℤ)
    exact abs_le.mpr (by omega)
  · rw [map_sub, mul_sub]
    linear_combination eq

variable {E : Type*} [Field E] {s r d : ℕ}

/-- `Π_{σ ∈ ν} (Y_σ - τ_σ) Π_ρ (Y_ρ - τ_ρ)^{μ(ρ)}`. -/
def transMono (τy : Fin s → E) (τf : Fin r → E) (ν : Sym (Option (Fin s)) d) (μ : Expo r d) :
    MvPolynomial (Fin s ⊕ Fin r) E :=
  ((((ν : Multiset (Option (Fin s))).filterMap id).map fun σ =>
      MvPolynomial.X (Sum.inl σ) - MvPolynomial.C (τy σ)).prod) *
    ∏ ρ, (MvPolynomial.X (Sum.inr ρ) - MvPolynomial.C (τf ρ)) ^ (μ.1 ρ : ℕ)

/-- `Ψ(v) = Q P_v(α, Y - τ)` for `P_v = Σ_i v_i z^{j_i} Y^{(ν_i, μ_i)}`. -/
def psiMap (Q : ℕ) (α : E) (τy : Fin s → E) (τf : Fin r → E) {N : ℕ} (j : Fin N → ℕ)
    (ν : Fin N → Sym (Option (Fin s)) d) (μ : Fin N → Expo r d) :
    (Fin N → ℤ) →+ MvPolynomial (Fin s ⊕ Fin r) E where
  toFun v := ∑ i, MvPolynomial.C ((Q : E) * (v i : E) * α ^ j i) * transMono τy τf (ν i) (μ i)
  map_zero' := by simp
  map_add' := by
    intro v w
    simp only [Pi.add_apply, Int.cast_add, mul_add, add_mul, map_add, sum_add_distrib]

theorem eval_psiMap {F : Type*} [NormedField F] [CompleteSpace F] (φ : E →+* F) (ξ : Fin s ⊕ Fin r → F) (Q : ℕ) (α : E)
    (τy : Fin s → E) (τf : Fin r → E) {N : ℕ} (j : Fin N → ℕ)
    (ν : Fin N → Sym (Option (Fin s)) d) (μ : Fin N → Expo r d) (v : Fin N → ℤ) :
    MvPolynomial.eval₂Hom φ ξ (psiMap Q α τy τf j ν μ v) =
      (Q : F) * ∑ i, (v i : F) * colVal (φ α) (fun σ => ξ (Sum.inl σ) - φ (τy σ))
        (fun ρ => ξ (Sum.inr ρ) - φ (τf ρ)) (j i) (ν i) (μ i) := by
  change MvPolynomial.eval₂Hom φ ξ (∑ i, MvPolynomial.C ((Q : E) * (v i : E) * α ^ j i) *
    transMono τy τf (ν i) (μ i)) = _
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold transMono colVal
  simp only [map_mul, map_multiset_prod, map_prod, map_pow, map_sub, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', map_natCast, map_intCast, Multiset.map_map, Function.comp_def]
  ring

/-- `ob(Σ_i v_i col_i) ≠ 0` for `v ≠ 0` and independent observations of the columns. -/
theorem ob_sum_ne_zero {K : Type*} [Field K] [CharZero K] {ι : Type*} (C : ι → Finset ℕ)
    (α : K) {N : ℕ} (col : Fin N → K⟦X⟧)
    (hli : LinearIndependent K fun i => ob C α (col i)) {v : Fin N → ℤ} (hv : v ≠ 0) :
    ob C α (∑ i, (v i : K) • col i) ≠ 0 := by
  rw [map_sum]
  simp_rw [map_smul]
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hi' : v i ≠ 0 := hi
  have := (Fintype.linearIndependent_iff.mp hli) (fun i => (v i : K)) h i
  exact hi' (by exact_mod_cast this)

/-- The support of an integer combination of columns. -/
theorem supp_sum {K : Type*} [Field K] {N R : ℕ} (col : Fin N → K⟦X⟧) (v : Fin N → ℤ)
    (Pf : Finset ℕ) (h : ∀ i, ∀ n < R, coeff n (col i) ≠ 0 → n ∈ Pf) :
    ∀ n < R, coeff n (∑ i, (v i : K) • col i) ≠ 0 → n ∈ Pf := by
  intro n hn hne
  rw [map_sum] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [PowerSeries.coeff_smul, smul_eq_mul] at hi
  exact h i n hn (right_ne_zero_of_mul hi)

end

end CandidateI.Thin.Arith
