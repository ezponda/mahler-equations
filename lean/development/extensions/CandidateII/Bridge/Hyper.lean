import CandidateII.Bridge.Functions

/-!
# Corollary 5.2 of Article II: hypertranscendence

`II185.cor52204` is the first assertion of Corollary 5.2 (`core:hyper`): independence over `ℂ(z)` of all
functions indexed in the Main Theorem, with Euler derivatives. `II185.hyper` derives from its conclusion
the independence over `ℂ(z)` of the ordinary derivatives of one solution. `hypertranscendental` composes
the two: no premise beyond the hypotheses of the Main Theorem remains.

`no_differential_equation` restates it for the function on the disc: no nonzero polynomial over
`ℂ[z]` in the derivatives of the solution vanishes identically on the disc.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

open II105 II106 II107

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]
    [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [Algebra K ℂ]

/-- **Corollary 5.2, last sentence.** Under the residual hypotheses and at permitted nodes, each
solution is hypertranscendental: its ordinary derivatives of all orders are algebraically independent
over `ℂ(z)` (`II185.base`, inside the fraction field of `ℂ[[z]]`). -/
theorem hypertranscendental (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (test : tests C t) (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (b : Block N) (g : G b.1) :
    AlgebraicIndependent II185.base (fun n : ℕ => II185.inc
      ((fun f : PowerSeries ℂ => PowerSeries.derivative f)^[n]
        (PowerSeries.map (algebraMap K ℂ) (hassePair 0 0 (F b g))))) :=
  II185.hyper N F (II185.cor52204 (C := C) t j N F hq hql test nodes sol) b g

/-! ### The function on the disc -/

/-- A series convergent on the disc whose sum vanishes on the disc is zero. -/
theorem eq_zero_of_fn {f : PowerSeries ℂ} (hf : Disc f) (h : ∀ z : ℂ, ‖z‖ < 1 → fn f z = 0) :
    f = 0 := by
  ext n
  have e : Set.EqOn (fn f) (fun _ => (0 : ℂ)) (Metric.ball 0 1) := fun z hz => h z (by simpa using hz)
  have h1 := (e.iteratedDeriv_of_isOpen Metric.isOpen_ball n) (show (0 : ℂ) ∈ Metric.ball 0 1 by simp)
  rw [iteratedDeriv_fn hf n (by simp), fn_zero, iteratedDeriv_const] at h1
  have h2 := PowerSeries.coeff_iterate_derivative f n 0
  have h3 : PowerSeries.coeff 0 ((fun g : PowerSeries ℂ => PowerSeries.derivative g)^[n] f) = 0 := by
    simpa using h1
  rw [show (fun g : PowerSeries ℂ => PowerSeries.derivative g)^[n] f =
    (⇑(PowerSeries.derivative (R := ℂ)))^[n] f from rfl, h2, zero_add] at h3
  have h4 : (((0 + 1 : ℕ).ascFactorial n : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ascFactorial_pos 0 n).ne'
  have h5 := (mul_eq_zero.mp h3).resolve_left h4
  rw [zero_add] at h5
  rw [h5, map_zero]

/-- The inclusion of `ℂ[z]` in the field `ℂ(z)` of `II185`. -/
def polyBase : Polynomial ℂ →+* II185.base :=
  (Polynomial.aeval (R := ℂ) (⟨II185.inc PowerSeries.X,
    IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)⟩ : II185.base)).toRingHom

theorem polyBase_apply (p : Polynomial ℂ) :
    ((polyBase p : II185.base) : II185.Fr) = II185.inc p.toPowerSeries := by
  have h : (algebraMap II185.base II185.Fr).comp polyBase =
      II185.inc.comp (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [polyBase, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C]
      rw [show (PowerSeries.C a : PowerSeries ℂ) = algebraMap ℂ (PowerSeries ℂ) a from rfl]
      change _ = algebraMap (PowerSeries ℂ) II185.Fr _
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    · simp only [polyBase, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      rfl
  exact congrArg (fun φ : Polynomial ℂ →+* II185.Fr => φ p) h

theorem polyBase_injective : Function.Injective polyBase := by
  intro p r h
  have h1 := congrArg (fun x : II185.base => (x : II185.Fr)) h
  simp only [polyBase_apply] at h1
  exact Polynomial.coe_injective ℂ (IsFractionRing.injective (PowerSeries ℂ) II185.Fr h1)

/-- **No algebraic differential equation.** Under the residual hypotheses and at permitted nodes, no
nonzero polynomial `P(z, Y_0, Y_1, …)` with coefficients in `ℂ[z]` satisfies
`P(z, F(z), F'(z), …) = 0` on the open unit disc. -/
theorem no_differential_equation (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (test : tests C t) (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (b : Block N) (g : G b.1)
    (P : MvPolynomial ℕ (Polynomial ℂ)) (hP : P ≠ 0) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ P.eval₂ (Polynomial.evalRingHom z)
      (fun n => iteratedDeriv n (fn (hassePair 0 0 (F b g))) z) ≠ 0 := by
  let f : PowerSeries ℂ := PowerSeries.map (algebraMap K ℂ) (hassePair 0 0 (F b g))
  let D : ℕ → PowerSeries ℂ := fun n => (fun h : PowerSeries ℂ => PowerSeries.derivative h)^[n] f
  have ff (z : ℂ) : fn f z = fn (hassePair 0 0 (F b g)) z := by
    simp [f, fn, PowerSeries.coeff_map]
  have hd : Disc f := by
    intro z hz
    simpa [f, PowerSeries.coeff_map] using disc_of_solves t hq (sol b g) 0 0 z hz
  have ind : AlgebraicIndependent II185.base (fun n => II185.inc (D n)) :=
    hypertranscendental (C := C) t j N F hq hql test nodes sol b g
  by_contra hno
  push Not at hno
  let Φ : PowerSeries ℂ := P.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) D
  have val (z : ℂ) (hz : ‖z‖ < 1) (R : MvPolynomial ℕ (Polynomial ℂ)) :
      atVal z (R.eval₂ (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) D)
        (R.eval₂ (Polynomial.evalRingHom z) (fun n => iteratedDeriv n (fn f) z)) := by
    induction R using MvPolynomial.induction_on with
    | C p =>
      rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
      have := atVal_aeval z p
      rwa [Polynomial.coe_aeval_eq_eval] at this
    | add p r hp hr =>
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
      exact hp.add hr
    | mul_X p n hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X,
        MvPolynomial.eval₂_X]
      exact hp.mul ⟨disc_iterate hd n z hz, (iteratedDeriv_fn hd n hz).symm⟩
  have zero : Φ = 0 := by
    refine eq_zero_of_fn (fun z hz => (val z hz P).1) (fun z hz => ?_)
    refine (val z hz P).2.trans ?_
    have := hno z hz
    rwa [← funext ff] at this
  have h1 : MvPolynomial.aeval (fun n => II185.inc (D n)) (MvPolynomial.map polyBase P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    have e : (algebraMap II185.base II185.Fr).comp polyBase =
        II185.inc.comp (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) :=
      RingHom.ext polyBase_apply
    rw [e]
    have := congrArg II185.inc zero
    rw [map_zero, MvPolynomial.hom_eval₂] at this
    exact this
  have h2 : MvPolynomial.map polyBase P = 0 :=
    ind (by rw [h1, map_zero])
  exact hP (MvPolynomial.map_injective _ polyBase_injective (by rw [h2, map_zero]))

end CandidateII.Bridge
