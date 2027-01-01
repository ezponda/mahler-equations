import CandidateII.Mixed.WireReduce
import Core.Read140

/-!
# Evaluating the relation of Lemma `mixed:reduction` (Article II, Lemma 5.9)

`axisPoly` is (mixed:components) as an identity of polynomials in one variable:
`R_i ∘ (A_i + B_i τ) + Σ_{par k = i} R_k ∘ D_k = (λ + μ τ) ∘ σ R_i`.
`relation_value` is the functional equation of the value `s = P(X) ∈ Ω`:
`s = Σ_i R_i(u_i) + λ σ s + μ (σ s)^ℓ`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Polynomial II131 II140
open scoped Classical in
/-- The sum of the components whose predecessor is `i`. -/
def nextComp {K Ω : Type} [Fintype K] [Field Ω] (D : K → Ω) (par : K → Option K)
    (R : K → Polynomial Ω) (i : K) : Polynomial Ω :=
  ∑ k ∈ Finset.univ.filter (fun k => par k = some i), (R k).comp (C (D k) * X)

theorem nextComp_eq {K Ω : Type} [Fintype K] [Field Ω] (D : K → Ω) (par : K → Option K)
    (R : K → Polynomial Ω) (i : K) [DecidablePred fun k => par k = some i] :
    nextComp D par R i =
      ∑ k ∈ Finset.univ.filter (fun k => par k = some i), (R k).comp (C (D k) * X) := by
  unfold nextComp
  congr

variable {K Ω E : Type} [Fintype K] [Field Ω] [Field E] {l : ℕ} [hp : Fact l.Prime]

theorem additive_zero {F : Type} [Field F] {P : F[X]} (h : AdditiveEval P) : P.eval 0 = 0 := by
  have := h 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem additive_coeff_zero {F : Type} [Field F] {P : F[X]} (h : AdditiveEval P) :
    P.coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, additive_zero h]

/-- (mixed:components) as a polynomial identity. -/
theorem axisPoly [Infinite Ω] (σ : Ω ≃+* Ω) (A B D : K → Ω) (par : K → Option K)
    (self : ∀ i, par i ≠ some i) (R : K → Polynomial Ω) (add : ∀ i, AdditiveEval (R i)) (lam mu : Ω)
    (law : ∀ y, ∑ i, (R i).eval (rows l A B D par y i) =
      lam * (∑ i, ((R i).map σ.toRingHom).eval (y i)) +
      mu * (∑ i, ((R i).map σ.toRingHom).eval (y i)) ^ l) (i : K) :
    (R i).comp (block l (A i) (B i)) + nextComp D par R i =
      (block l lam mu).comp ((R i).map σ.toRingHom) := by
  classical
  apply Polynomial.funext
  intro t
  have h := relation_axis σ A B D par self R add lam mu law i t
  simp only [nextComp, eval_add, eval_comp, block, eval_mul, eval_C, eval_X, eval_pow, eval_finsetSum]
  exact h

/-- An additive polynomial over `Ω` is additive on every extension. -/
theorem additive_ext {Ω E : Type} [Field Ω] [Field E] (l : ℕ) [hp : Fact l.Prime] [CharP Ω l]
    [Infinite Ω] (ι : Ω →+* E) {P : Polynomial Ω} (h : AdditiveEval P) (x y : E) :
    P.eval₂ ι (x + y) = P.eval₂ ι x + P.eval₂ ι y := by
  have : CharP E l := charP_of_injective_ringHom ι.injective l
  rw [eval₂_eq_sum, eval₂_eq_sum, eval₂_eq_sum, Polynomial.sum, Polynomial.sum, Polynomial.sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨j, rfl⟩ := II129.powers l P h hn
  rw [add_pow_char_pow, mul_add]

theorem relation_value [CharP Ω l] [Infinite Ω] (ι : Ω →+* E) (σ : Ω ≃+* Ω)
    (τ : E ≃+* E) (comm : ∀ a, τ (ι a) = ι (σ a)) (A B D : K → Ω) (par : K → Option K)
    (R : K → Polynomial Ω) (add : ∀ i, AdditiveEval (R i)) (lam mu : Ω)
    (axis : ∀ i, (R i).comp (block l (A i) (B i)) + nextComp D par R i =
      (block l lam mu).comp ((R i).map σ.toRingHom))
    (x : K → E) (u : K → Ω)
    (sol : ∀ i, ι (u i) + rows l (ι ∘ A) (ι ∘ B) (ι ∘ D) par (τ ∘ x) i = x i)
    (s : Ω) (hs : ∑ i, (R i).eval₂ ι (x i) = ι s) :
    s = ∑ i, (R i).eval (u i) + (lam * σ s + mu * (σ s) ^ l) := by
  classical
  have : CharP E l := charP_of_injective_ringHom ι.injective l
  have adE := fun i => additive_ext l ι (add i)
  apply ι.injective
  -- the axis identity on E
  have axE : ∀ i (t : E), (R i).eval₂ ι (ι (A i) * t + ι (B i) * t ^ l) +
      ∑ k ∈ Finset.univ.filter (fun k => par k = some i), (R k).eval₂ ι (ι (D k) * t) =
      ι lam * ((R i).map σ.toRingHom).eval₂ ι t + ι mu * (((R i).map σ.toRingHom).eval₂ ι t) ^ l := by
    intro i t
    have h := congrArg (Polynomial.eval₂ ι t) (axis i)
    simpa only [nextComp, eval₂_add, eval₂_comp, block, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow,
      eval₂_finsetSum] using h
  have sg : ∀ i (t : E), ((R i).map σ.toRingHom).eval₂ ι (τ t) = τ ((R i).eval₂ ι t) := by
    intro i t
    rw [eval₂_map]
    have := hom_eval₂ (R i) ι τ.toRingHom t
    rw [show τ.toRingHom.comp ι = ι.comp σ.toRingHom from RingHom.ext comm] at this
    exact this.symm
  have hp2 : ∑ i, (R i).eval₂ ι (ι (D i) * (par i).elim 0 (τ ∘ x)) =
      ∑ i, ∑ k ∈ Finset.univ.filter (fun k => par k = some i),
        (R k).eval₂ ι (ι (D k) * τ (x i)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases hk : par k with
    | none =>
      simp only [Option.elim_none, mul_zero, reduceCtorEq, ite_false, Finset.sum_const_zero]
      rw [← ι.map_zero, eval₂_at_apply, additive_zero (add k)]
    | some j =>
      simp only [Option.elim_some, Function.comp_apply, Option.some.injEq]
      rw [Finset.sum_ite_eq Finset.univ j, ite_eq_left (Finset.mem_univ j)]
  rw [← hs]
  calc ∑ i, (R i).eval₂ ι (x i)
      = ∑ i, ((R i).eval₂ ι (ι (u i)) + ((R i).eval₂ ι (ι (A i) * τ (x i) + ι (B i) * τ (x i) ^ l)
          + (R i).eval₂ ι (ι (D i) * (par i).elim 0 (τ ∘ x)))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← adE, ← adE]
        exact congrArg (fun y => (R i).eval₂ ι y) (sol i).symm
    _ = ι (∑ i, (R i).eval (u i)) + ∑ i, ((R i).eval₂ ι (ι (A i) * τ (x i) + ι (B i) * τ (x i) ^ l)
          + ∑ k ∈ Finset.univ.filter (fun k => par k = some i),
              (R k).eval₂ ι (ι (D k) * τ (x i))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hp2, map_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => eval₂_at_apply _ _
    _ = ι (∑ i, (R i).eval (u i)) + (ι lam * τ (ι s) + ι mu * (τ (ι s)) ^ l) := by
        congr 1
        rw [← hs, map_sum, sum_pow_char, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [axE, sg]
    _ = _ := by rw [comm, map_add, map_add, map_mul, map_mul, map_pow]

end CandidateII.Mixed
