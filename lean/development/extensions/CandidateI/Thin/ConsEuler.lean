import CandidateI.Thin.ConsIdent
import ArticleStatements

/-!
# Corollary `steps` as printed, for the Euler derivatives `(θ^j F_l)(z^n)`

Article I, `papers/I/thin.tex`, Corollary `steps` and its proof. With the stable Euler operator
`ArticleI.Manuscript.theta` (`θ f = ∑ n f_n z^n`) and `euler j = θ^[j]`:
`θ(F(z^b)) = b (θF)(z^b)` (`theta_V`), `θ Θ_{k,χ} = Θ_{k+1,χ}` and `θ ι = ι` (`theta_basisSeed`),
so `θ^j F_l` is the normalized solution of `G = θ^jΘ_l + ∑_i a_i b_i^j G(z^{b_i})`
(`euler_equation`), that is, `F` of the single entry `1/P_l^{(j)}`,
`P^{(j)} = 1 − ∑_i a_i b_i^j X^{ν(b_i)}`, at the seed `θ^jΘ_l` (`ConsIdent.action_single_eq`).
`steps_printed_euler`, `steps_printed_euler_ev`: Corollary `steps` for every finite list
`(θ^{j_i} F_{l_i})(z^{n_i})`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset CandidateI.Thin.Final
open BetaI
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

variable {m : ℕ}

theorem coeff_theta (f : Series) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : K) * PowerSeries.coeff n f := by
  simp only [theta, PowerSeries.coeff_mk]

theorem theta_add (f g : Series) : theta (f + g) = theta f + theta g := by
  ext n
  simp only [coeff_theta, map_add, mul_add]

theorem theta_smul (c : K) (f : Series) : theta (c • f) = c • theta f := by
  ext n
  simp only [coeff_theta, PowerSeries.coeff_smul, smul_eq_mul]
  ring

theorem theta_sum {ι : Type} (s : Finset ι) (f : ι → Series) :
    theta (∑ i ∈ s, f i) = ∑ i ∈ s, theta (f i) := by
  ext n
  simp only [coeff_theta, map_sum, Finset.mul_sum]

theorem theta_V (d : ℕ) (f : Series) : theta (V d f) = (d : K) • V d (theta f) := by
  ext n
  simp only [coeff_theta, V, PowerSeries.coeff_mk, PowerSeries.coeff_smul, smul_eq_mul]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [Nat.mul_div_cancel_left k hd]
      push_cast
      ring
  · simp

theorem constantCoeff_theta (f : Series) : PowerSeries.constantCoeff (theta f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_theta, Nat.cast_zero, zero_mul]

/-- The seed of `θ Θ`: weight raised by one (`θ ι = ι`). -/
def raise : Option Label → Option Label
  | none => none
  | some a => some { a with weight := a.weight + 1 }

theorem theta_basisSeed (θ : Option Label) : theta (basisSeed θ) = basisSeed (raise θ) := by
  ext n
  rw [coeff_theta]
  cases θ with
  | none =>
    simp only [raise, basisSeed, seed, seedSequence, PowerSeries.coeff_mk]
    split_ifs with h0
    · rw [mul_zero]
    · by_cases h1 : n = 1
      · subst h1
        simp
      · simp [impulse, h1]
  | some a =>
    simp only [raise, basisSeed, seed, seedSequence, PowerSeries.coeff_mk]
    split_ifs with h0
    · rw [mul_zero]
    · rw [labelValue, labelValue]
      dsimp only
      ring

theorem theta_equation (b : Fin m → ℕ) (θ : Option Label) (a : Fin m → K) (F : Series)
    (hF : F = basisSeed θ + ∑ k, a k • V (b k) F) :
    theta F = basisSeed (raise θ) + ∑ k, (a k * (b k : K)) • V (b k) (theta F) := by
  conv_lhs => rw [hF]
  rw [theta_add, theta_basisSeed, theta_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [theta_smul, theta_V, smul_smul]

/-- `θ^j F` solves `G = θ^jΘ + ∑_k a_k b_k^j G(z^{b_k})`. -/
theorem euler_equation (b : Fin m → ℕ) (θ : Option Label) (a : Fin m → K) (F : Series)
    (hF : F = basisSeed θ + ∑ k, a k • V (b k) F) (j : ℕ) :
    euler j F = basisSeed (raise^[j] θ) + ∑ k, (a k * (b k : K) ^ j) • V (b k) (euler j F) := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_one, Function.iterate_zero, id]
    exact hF
  | succ j ih =>
    have h1 : euler (j + 1) F = theta (euler j F) := Function.iterate_succ_apply' theta j F
    rw [h1]
    refine (theta_equation b _ _ _ ih).trans ?_
    rw [Function.iterate_succ_apply']
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ, mul_assoc]

theorem constantCoeff_euler (F : Series) (hF0 : PowerSeries.constantCoeff F = 0) (j : ℕ) :
    PowerSeries.constantCoeff (euler j F) = 0 := by
  cases j with
  | zero => exact hF0
  | succ j =>
    have h1 : euler (j + 1) F = theta (euler j F) := Function.iterate_succ_apply' theta j F
    rw [h1, constantCoeff_theta]

/-- **Corollary `steps` as printed**, for the list `(θ^{j_i} F_{l_i})(z^{n_i})`: trace at `p` in
`{x(c)}` (empty if `p` divides every `b_k`), (a), (c) and the rank-and-ideal statement. -/
theorem steps_printed_euler {H : Type} [Fintype H] (b : Fin m → ℕ) (hb : ∀ k, 2 ≤ b k)
    {p : ℕ} (hp : p.Prime) (c : ℕ) (hc : ∀ k, ¬ p ∣ b k → ∃ r, b k = c ^ r)
    (θ : H → Option Label) (a : H → Fin m → K) (F : H → Series)
    (hF0 : ∀ l, PowerSeries.constantCoeff (F l) = 0)
    (hF : ∀ l, F l = basisSeed (θ l) + ∑ k, a l k • V (b k) (F l))
    {I : Type} [Fintype I] (l : I → H) (j : I → ℕ) (n : I → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ∃ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (A : I → L → RowRing S),
      p ∈ S ∧ (∀ i j, RegularOperator S (A i j)) ∧
      (∀ i, action hs (A i) = V (n i) (euler (j i) (F (l i)))) ∧
      trace A p ⊆ {Fam.xvec S c} ∧ ((∀ k, p ∣ b k) → trace A p = ∅) ∧
      ∀ (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
        (φ : K →+* I4Descenso.evaluationField v) (α : K), α ≠ 0 → ‖φ α‖ < 1 →
        ∀ y : I → I4Descenso.evaluationField v,
          (∀ i, Absolute φ (φ α) (V (n i) (euler (j i) (F (l i)))) (y i)) →
          PartA φ A α y ∧ PartC φ A α y ∧
          I4Descenso.Specialization.RankAndIdeal φ
            (fun i => V (n i) (euler (j i) (F (l i)))) α y :=
  steps_printed b hb hp c hc (fun i => raise^[j i] (θ (l i)))
    (fun i k => a (l i) k * (b k : K) ^ j i) (fun i => euler (j i) (F (l i)))
    (fun i => constantCoeff_euler _ (hF0 (l i)) (j i))
    (fun i => euler_equation b _ _ _ (hF (l i)) (j i)) id n hn

/-- **Corollary `steps` as printed, (b)**, for the list `(θ^{j_i} F_{l_i})(z^{n_i})`, from
Lemma `ev`. -/
theorem steps_printed_euler_ev (hev : ∀ S : Alphabet, PrimeSet S → MinimalSumsHypothesis S)
    {H : Type} [Fintype H] (b : Fin m → ℕ) (hb : ∀ k, 2 ≤ b k)
    {p : ℕ} (hp : p.Prime) (c : ℕ) (hc : ∀ k, ¬ p ∣ b k → ∃ r, b k = c ^ r)
    (θ : H → Option Label) (a : H → Fin m → K) (F : H → Series)
    (hF0 : ∀ l, PowerSeries.constantCoeff (F l) = 0)
    (hF : ∀ l, F l = basisSeed (θ l) + ∑ k, a l k • V (b k) (F l))
    {I : Type} [Fintype I] (l : I → H) (j : I → ℕ) (n : I → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ∃ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (A : I → L → RowRing S),
      (∀ i, action hs (A i) = V (n i) (euler (j i) (F (l i)))) ∧
      ∀ (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
        (φ : K →+* I4Descenso.evaluationField v) (α : K), α ≠ 0 → ‖φ α‖ < 1 →
        ∀ y : I → I4Descenso.evaluationField v,
          (∀ i, Absolute φ (φ α) (V (n i) (euler (j i) (F (l i)))) (y i)) →
          PartA φ A α y ∧ PartB φ A α y ∧ PartC φ A α y :=
  steps_printed_ev hev b hb hp c hc (fun i => raise^[j i] (θ (l i)))
    (fun i k => a (l i) k * (b k : K) ^ j i) (fun i => euler (j i) (F (l i)))
    (fun i => constantCoeff_euler _ (hF0 (l i)) (j i))
    (fun i => euler_equation b _ _ _ (hF (l i)) (j i)) id n hn

end
end CandidateI.Thin.Cons
