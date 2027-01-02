import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Weights.SeedValues
import CandidateI.Weights.DerivativeWeights
import CandidateI.Principal
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Article I, Corollary 16.11 (parameter derivatives)

`E_Θ(x) = ∑_{u ∈ ℕ^S} Θ(α^{s(u)}) x^u`, `s(u) = ∏_p p^{u_p}`, for `Θ(z) = z` and `Θ(z) = z / (1 - z)`.

* `corollary_16_11_first`, `corollary_16_11_second`: the two assertions.
* `corollary_16_11`: both together.
* `entire_16_11`: the series converge absolutely, all successive partial derivatives exist, and they are the
  series differentiated term by term.
* `zero_vector_16_11`: at the zero vector every derivative lies in `K`.

The first assertion uses Theorem 14.1, that is, input (b). The second uses Theorem B and no external input.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI ArticleI.Manuscript I4Base I4Contacto I6B

variable {S : Alphabet}

/-! ### First family -/

/-- The first assertion for a finite family, from the ideal of Theorem 14.1. -/
theorem first_family {I : Type} [Fintype I] (l : I → S → K) (j : I → S → ℕ)
    (inj : Function.Injective fun i => (l i, j i)) (nz : ∀ i, l i ≠ 0) (α : K)
    (ideal : RingHom.ker (MvPolynomial.aeval (fun i => embed ((0 : I → K) i) + ∑' a : S →₀ ℕ,
        embed (MvPowerSeries.coeff a (symb (l i) (j i))) * embed α ^ index S a) :
          MvPolynomial I K →ₐ[K] ℂ).toRingHom =
      Ideal.span {P | ∃ (c : I → K) (k : K),
        (∑ i, c i • symb (l i) (j i)) ∈ Operators.polynomialRows S ∧
        embed k = ∑' a : S →₀ ℕ,
          embed (MvPowerSeries.coeff a (∑ i, c i • symb (l i) (j i))) * embed α ^ index S a ∧
        P = (∑ i, MvPolynomial.C (c i) * (MvPolynomial.X i - MvPolynomial.C ((0 : I → K) i))) -
          MvPolynomial.C k}) :
    AlgebraicIndependent K fun i =>
      derivSeries (seedCoeff S (embed α) false) (j i) fun p => embed (l i p) := by
  have bot : Ideal.span {P | ∃ (c : I → K) (k : K),
        (∑ i, c i • symb (l i) (j i)) ∈ Operators.polynomialRows S ∧
        embed k = ∑' a : S →₀ ℕ,
          embed (MvPowerSeries.coeff a (∑ i, c i • symb (l i) (j i))) * embed α ^ index S a ∧
        P = (∑ i, MvPolynomial.C (c i) * (MvPolynomial.X i - MvPolynomial.C ((0 : I → K) i))) -
          MvPolynomial.C k} = (⊥ : Ideal (MvPolynomial I K)) := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨c, k, mem, e, rfl⟩
    have c0 : c = 0 := funext fun i =>
      symb_independent_family l j univ inj.injOn (fun i _ => nz i) c mem i (mem_univ i)
    subst c0
    have k0 : k = 0 := embed.injective (by rw [e]; simp)
    simp [k0]
  rw [bot] at ideal
  have h := algebraicIndependent_iff_ker_eq_bot.mpr ideal
  have e : (fun i => derivSeries (seedCoeff S (embed α) false) (j i) fun p => embed (l i p)) =
      fun i => embed ((0 : I → K) i) + ∑' a : S →₀ ℕ,
        embed (MvPowerSeries.coeff a (symb (l i) (j i))) * embed α ^ index S a := by
    funext i
    rw [derivSeries_symb, Pi.zero_apply, map_zero, zero_add]
    rfl
  rw [e]
  exact h

/-! ### Second family -/

theorem index_dvd_iff (hS : PrimeSet S) (a : S →₀ ℕ) {n : ℕ} (hn : n ≠ 0) :
    index S a ∣ n ↔ ∀ p : S, a p ≤ padicValNat p.val n := by
  constructor
  · intro h p
    have : Fact p.val.Prime := ⟨hS p p.property⟩
    exact (padicValNat_dvd_iff_le hn).1
      ((Finset.dvd_prod_of_mem (fun p : S => p.val ^ a p) (mem_univ p)).trans h)
  · intro h
    have key : ∀ T : Finset S, ∏ p ∈ T, p.val ^ a p ∣ n := by
      intro T
      induction T using Finset.induction_on with
      | empty => exact one_dvd n
      | @insert q T hq ih =>
        have : Fact q.val.Prime := ⟨hS q q.property⟩
        rw [prod_insert hq]
        refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.prod_right fun p hp => ?_)
          ((padicValNat_dvd_iff_le hn).2 (h q)) ih
        exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hS q q.property) (hS p p.property)).2
          fun e => hq ((Subtype.ext e : q = p) ▸ hp))
    exact key univ

/-- The Taylor coefficient of index `n` of `F_B`, `B = B_{λ,j}` in the component of `z / (1 - z)`. -/
theorem lambert_coefficient (hS : PrimeSet S) (l : S → K) (j : S → ℕ) (n : ℕ) :
    PowerSeries.coeff n (Operators.action hS (vecSymb true l j)) =
      if n = 0 then 0 else ∏ p : S, partialSum (l p) (j p) (padicValNat p.val n) := by
  classical
  rw [action_vecSymb]
  split_ifs with hn
  · subst hn
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, operateRow_zeroCoeff]
  rw [operateRow_read hS _ (basisZero _)]
  have cV (a : S →₀ ℕ) : PowerSeries.coeff n (V (index S a) (basisSeed (seedLabel true))) =
      if index S a ∣ n then (1 : K) else 0 := by
    rw [V, PowerSeries.coeff_mk]
    split_ifs with d
    · have ne : n / index S a ≠ 0 :=
        (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d) (indexPos hS a)).ne'
      rw [seedLabel, Thin.Cons.basisSeed_one, PowerSeries.coeff_mk, ite_eq_right ne]
    · rfl
  simp only [cV, partialSum]
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_of_injOn (fun x : S → ℕ => Finsupp.equivFunOnFinite.symm x)
    (fun x _ y _ h => Finsupp.equivFunOnFinite.symm.injective h) (fun x hx => ?_)
    (fun a _ out => ?_) fun x hx => ?_
  · have hx' : ∀ p, x p ≤ padicValNat p.val n := fun p => by
      simpa [Nat.lt_succ_iff] using Fintype.mem_piFinset.1 (mem_coe.1 hx) p
    have d := (index_dvd_iff hS (Finsupp.equivFunOnFinite.symm x) hn).2 hx'
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) d
    simpa [operatorTerms] using le
  · rw [ite_eq_right, mul_zero]
    intro d
    refine out ⟨a, ?_, Finsupp.equivFunOnFinite.symm_apply_apply a⟩
    refine mem_coe.2 (Fintype.mem_piFinset.2 fun p => ?_)
    simpa [Nat.lt_succ_iff] using (index_dvd_iff hS a hn).1 d p
  · have hx' : ∀ p, x p ≤ padicValNat p.val n := fun p => by
      simpa [Nat.lt_succ_iff] using Fintype.mem_piFinset.1 hx p
    rw [ite_eq_left ((index_dvd_iff hS (Finsupp.equivFunOnFinite.symm x) hn).2 hx'), mul_one,
      coeff_symb]
    rfl

/-- The second assertion for a finite family, from Theorem B.
Uses: none. -/
theorem second_family {I : Type} [Fintype I] (hS : PrimeSet S) (l : I → S → K) (j : I → S → ℕ)
    (inj : Function.Injective fun i => (l i, j i)) (nz : ∀ i, l i ≠ 0)
    (root : ∀ i p, ZeroOrRoot (l i p)) (α : K) (α0 : α ≠ 0) (lt : ‖embed α‖ < 1) :
    AlgebraicIndependent K fun i =>
      derivSeries (seedCoeff S (embed α) true) (j i) fun p => embed (l i p) := by
  choose M b D w hw using fun i => exists_weight hS (root i) (j i)
  have co (i : I) (n : ℕ) :
      PowerSeries.coeff n (Operators.action hS (vecSymb true (l i) (j i))) = (w i).seq n := by
    rw [lambert_coefficient, hw]
  obtain ⟨-, -, -, ideal⟩ := article_I_B hS w ⟨α0, lt⟩
  have val (i : I) : ∑' n, embed ((w i).seq n) * embed α ^ n =
      derivSeries (seedCoeff S (embed α) true) (j i) fun p => embed (l i p) := by
    rw [← (derivative_hasSum hS embed lt true (l i) (j i)).tsum_eq]
    exact tsum_congr fun n => by rw [placeTerm, co]
  have bot : Ideal.span {p | ∃ (c : I → K) (z : K),
      Periodic (fun n => ∑ i, c i * (w i).seq n) ∧
      HasSum (fun n => embed (∑ i, c i * (w i).seq n) * embed α ^ n) (embed z) ∧
      p = (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) - MvPolynomial.C z} =
        (⊥ : Ideal (MvPolynomial I K)) := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨c, z, per, sum, rfl⟩
    have c0 : c = 0 := by
      refine vecSymb_independent (fun _ => true) l j
        (fun x y h => inj (by simpa using h)) nz c ?_
      refine (Operators.actionCriterion hS (fun i => vecSymb true (l i) (j i))
        (fun i k => vecSymb_regular _ _ _ k) c).1 ?_
      have e : ∑ i, c i • Operators.action hS (vecSymb true (l i) (j i)) =
          PowerSeries.mk fun n => ∑ i, c i * (w i).seq n := by
        refine PowerSeries.ext fun n => ?_
        rw [map_sum, PowerSeries.coeff_mk]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, co]
      rw [e]
      exact periodic_rational per
    subst c0
    have z0 : z = 0 := by
      refine embed.injective (sum.unique ?_)
      simp
    simp [z0]
  have h : AlgebraicIndependent K fun i => ∑' n, embed ((w i).seq n) * embed α ^ n :=
    algebraicIndependent_iff_ker_eq_bot.mpr (ideal.trans bot)
  rwa [funext val] at h

/-! ### The statements -/

/-- The series of `E_Θ`, in the notation of `derivSeries`. -/
theorem mixed_seed (hS : PrimeSet S) {t : ℂ} (ht : ‖t‖ < 1) (Θ : Bool) (l : List S) :
    l.foldr partialDeriv (fun x => ∑' u : S →₀ ℕ, seedCoeff S t Θ u * ∏ p, x p ^ u p) =
      derivSeries (seedCoeff S t Θ) fun p => l.count p :=
  mixed_eq (seedCoeff_rapid hS ht Θ) l

/-- The first assertion of Corollary 16.11, from the statement of Theorem 14.1. -/
theorem first_of_theorem_14_1 [ExternalInput.Logarithms] (theorem_14_1 : type_of% @Principal.theorem_14_1) (hS : PrimeSet S)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) (w : (S → ℕ) → List S)
    (hw : ∀ j p, (w j).count p = j p) :
    let E : (S → ℂ) → ℂ := fun x => ∑' u : S →₀ ℕ, embed α ^ index S u * ∏ p, x p ^ u p
    AlgebraicIndependent K fun i : (S → ℕ) × {l : S → K // l ≠ 0} =>
      (w i.1).foldr partialDeriv E fun p => embed (i.2.val p) := by
  intro E
  have e (j : S → ℕ) : (w j).foldr partialDeriv E = derivSeries (seedCoeff S (embed α) false) j :=
    (mixed_seed hS lt false (w j)).trans (by rw [funext (hw j)])
  simp only [e]
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  have : Fintype t := ht.fintype
  exact first_family (fun i : t => i.val.2.val) (fun i => i.val.1)
    (fun x y h => Subtype.ext (Prod.ext (congrArg Prod.snd h) (Subtype.ext (congrArg Prod.fst h))))
    (fun i => i.val.2.property) α (theorem_14_1 hS _ (fun i => symb_regular _ _) 0 α nz lt).2.2

/-- **Corollary 16.11** (Parameter derivatives; label `app:weightder`), first assertion, `Θ(z) = z`.
`w j` is any succession of partial derivatives that contains `∂/∂x_p` exactly `j_p` times, so that
`(w j).foldr partialDeriv E` is `∂_x^j E`.
Uses: input (b).
Difference: `S` may be empty; the family is then empty. -/
theorem corollary_16_11_first [ExternalInput.Logarithms] (hS : PrimeSet S) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1)
    (w : (S → ℕ) → List S) (hw : ∀ j p, (w j).count p = j p) :
    let E : (S → ℂ) → ℂ := fun x => ∑' u : S →₀ ℕ, embed α ^ index S u * ∏ p, x p ^ u p
    AlgebraicIndependent K fun i : (S → ℕ) × {l : S → K // l ≠ 0} =>
      (w i.1).foldr partialDeriv E fun p => embed (i.2.val p) :=
  first_of_theorem_14_1 @Principal.theorem_14_1 hS α nz lt w hw

/-- **Corollary 16.11** (label `app:weightder`), second assertion, `Θ(z) = z / (1 - z)`: each coordinate of
`λ` is zero or a root of unity.
Uses: none.
Difference: `S` may be empty; the family is then empty. -/
theorem corollary_16_11_second (hS : PrimeSet S) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1)
    (w : (S → ℕ) → List S) (hw : ∀ j p, (w j).count p = j p) :
    let E : (S → ℂ) → ℂ := fun x =>
      ∑' u : S →₀ ℕ, embed α ^ index S u / (1 - embed α ^ index S u) * ∏ p, x p ^ u p
    AlgebraicIndependent K fun i : (S → ℕ) ×
        {l : S → K // l ≠ 0 ∧ ∀ p, l p = 0 ∨ ∃ m : ℕ, 0 < m ∧ l p ^ m = 1} =>
      (w i.1).foldr partialDeriv E fun p => embed (i.2.val p) := by
  intro E
  have e (j : S → ℕ) : (w j).foldr partialDeriv E = derivSeries (seedCoeff S (embed α) true) j :=
    (mixed_seed hS lt true (w j)).trans (by rw [funext (hw j)])
  simp only [e]
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  have : Fintype t := ht.fintype
  exact second_family hS (fun i : t => i.val.2.val) (fun i => i.val.1)
    (fun x y h => Subtype.ext (Prod.ext (congrArg Prod.snd h) (Subtype.ext (congrArg Prod.fst h))))
    (fun i => i.val.2.property.1) (fun i => i.val.2.property.2) α nz lt

/-- **Corollary 16.11** (Parameter derivatives; label `app:weightder`), both assertions.
Uses: input (b), in the first assertion only (see `corollary_16_11_second`). -/
theorem corollary_16_11 [ExternalInput.Logarithms] (hS : PrimeSet S) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1)
    (w : (S → ℕ) → List S) (hw : ∀ j p, (w j).count p = j p) :
    let E₀ : (S → ℂ) → ℂ := fun x => ∑' u : S →₀ ℕ, embed α ^ index S u * ∏ p, x p ^ u p
    let E₁ : (S → ℂ) → ℂ := fun x =>
      ∑' u : S →₀ ℕ, embed α ^ index S u / (1 - embed α ^ index S u) * ∏ p, x p ^ u p
    (AlgebraicIndependent K fun i : (S → ℕ) × {l : S → K // l ≠ 0} =>
      (w i.1).foldr partialDeriv E₀ fun p => embed (i.2.val p)) ∧
    AlgebraicIndependent K fun i : (S → ℕ) ×
        {l : S → K // l ≠ 0 ∧ ∀ p, l p = 0 ∨ ∃ m : ℕ, 0 < m ∧ l p ^ m = 1} =>
      (w i.1).foldr partialDeriv E₁ fun p => embed (i.2.val p) :=
  ⟨corollary_16_11_first hS α nz lt w hw, corollary_16_11_second hS α nz lt w hw⟩

/-- The sentences before Corollary 16.11: both series converge absolutely on `ℂ^S`; every succession of
partial derivatives exists, and is the series differentiated term by term; every `j` is the count of some
succession. `seedCoeff S t Θ u` is `t^{s(u)}` for `Θ = false` and `t^{s(u)} / (1 - t^{s(u)})` for `Θ = true`.
Uses: none. -/
theorem entire_16_11 (hS : PrimeSet S) {t : ℂ} (ht : ‖t‖ < 1) (Θ : Bool) :
    let E : (S → ℂ) → ℂ := fun x => ∑' u : S →₀ ℕ, seedCoeff S t Θ u * ∏ p, x p ^ u p
    (∀ x : S → ℂ, Summable fun u : S →₀ ℕ => ‖seedCoeff S t Θ u * ∏ p, x p ^ u p‖) ∧
    (∀ (l : List S) (p : S) (x : S → ℂ), DifferentiableAt ℂ
      (fun s => l.foldr partialDeriv E (Function.update x p s)) (x p)) ∧
    (∀ (l : List S) (x : S → ℂ), l.foldr partialDeriv E x = ∑' u : S →₀ ℕ, seedCoeff S t Θ u *
      ∏ p, ((u p).descFactorial (l.count p) : ℂ) * x p ^ (u p - l.count p)) ∧
    ∀ j : S → ℕ, ∃ l : List S, ∀ p, l.count p = j p := by
  have hc := seedCoeff_rapid hS ht Θ
  refine ⟨fun x => ?_, fun l p x => ?_, fun l x => ?_, exists_word⟩
  · refine (derivSeries_summable hc 0 x).congr fun u => ?_
    simp [dcoef]
  · rw [mixed_seed hS ht Θ l]
    exact (hasDerivAt_derivSeries hc _ p x).differentiableAt
  · rw [mixed_seed hS ht Θ l]
    rfl

/-- After Corollary 16.11: at the zero vector every derivative is algebraic; it is
`∏_p j_p! · Θ(α^{s(j)})`.
Uses: none. -/
theorem zero_vector_16_11 (hS : PrimeSet S) (α : K) (lt : ‖embed α‖ < 1) (Θ : Bool) (l : List S) :
    ∃ k : K, l.foldr partialDeriv
      (fun x => ∑' u : S →₀ ℕ, seedCoeff S (embed α) Θ u * ∏ p, x p ^ u p) 0 = embed k := by
  classical
  let j : S →₀ ℕ := Finsupp.equivFunOnFinite.symm fun p => l.count p
  refine ⟨seedCoeff S α Θ j * ∏ p, ((l.count p).factorial : K), ?_⟩
  rw [mixed_seed hS lt Θ l, derivSeries, tsum_eq_single j fun u hu => ?_]
  · have e : seedCoeff S (embed α) Θ j = embed (seedCoeff S α Θ j) := by
      cases Θ <;> simp [seedCoeff]
    rw [map_mul, e, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Pi.zero_apply, dcoef_zero_left, map_natCast]
    exact ite_eq_left rfl
  · obtain ⟨p, hp⟩ : ∃ p, u p ≠ l.count p := by
      by_contra no
      push Not at no
      exact hu (Finsupp.ext no)
    rw [Finset.prod_eq_zero (mem_univ p), mul_zero]
    rw [Pi.zero_apply, dcoef_zero_left, ite_eq_right hp]

end
end CandidateI.Weights
