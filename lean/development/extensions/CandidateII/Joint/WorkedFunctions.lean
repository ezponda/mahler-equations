import CandidateII.Joint.FailingTestsTools
import Core.Terminal266
import Core.Disc178

/-!
# The three functions of the worked example (Article II, Section 5.1, after Corollary 5.1)

Printed text: "in (`main:worked`) the three chosen functions are independent over `K(z)` by the nonzero
determinant and Corollary 3.12 (applied to labels `1, 3, 9` in `x = z⁴`, then extending scalars from `K(z⁴)`
to the algebraic extension `K(z)`), yet at `-1/2` there is an affine relation among the three values."

* `two_steps`: the two-step identity (`main:two`) for power series.
* `functions_independent`: `F(z), F(z⁴), F(z³⁶)` are algebraically independent over `ℂ(z)` (`II185.base`), for the
  function `F` of (`main:coupled`) with `t = 224/79`.

The relation among the values at `-1/2` is `II178.printedIdeal204`.

Difference: the base field is `ℂ(z)`, which contains `K(z)`; so the statement is stronger. The scalars are
extended by `II266.dilateAI`, and the determinant enters as the coefficient `c(z)` of `F(z¹²)`, whose value at
zero is `2`.

Uses the commutative algebra of OpenAI's library through Theorem A.1. No other external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Worked
open II106 II175 II177 II178 II185 II265 PowerSeries

local instance primeThreeW : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### Power series that are rational functions -/

/-- The power series `g` is a rational function of `z`. -/
def IsRational (g : PowerSeries ℂ) : Prop := inc g ∈ base

theorem inc_injective : Function.Injective inc := IsFractionRing.injective (PowerSeries ℂ) Fr

theorem IsRational.add {g h : PowerSeries ℂ} (hg : IsRational g) (hh : IsRational h) : IsRational (g + h) := by
  unfold IsRational
  rw [map_add]
  exact base.add_mem hg hh

theorem IsRational.mul {g h : PowerSeries ℂ} (hg : IsRational g) (hh : IsRational h) : IsRational (g * h) := by
  unfold IsRational
  rw [map_mul]
  exact base.mul_mem hg hh

theorem isRational_C (c : ℂ) : IsRational (C c) := by
  have h : inc (C c) = algebraMap ℂ Fr c := by
    rw [IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) Fr]
    rfl
  unfold IsRational
  rw [h]
  exact base.algebraMap_mem c

theorem isRational_X : IsRational X := IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)

theorem isRational_one_add (c : ℂ) : IsRational (1 + C c * X) := by
  have h := (isRational_C 1).add ((isRational_C c).mul isRational_X)
  rwa [map_one] at h

theorem IsRational.of_mul {g h k : PowerSeries ℂ} (hh : IsRational h) (hk : IsRational k) (h0 : h ≠ 0)
    (e : g * h = k) : IsRational g := by
  have n : inc h ≠ 0 := fun H => h0 (inc_injective (H.trans (map_zero inc).symm))
  have e' : inc g = inc k * (inc h)⁻¹ := by
    rw [← e, map_mul, mul_assoc, mul_inv_cancel₀ n, mul_one]
  unfold IsRational
  rw [e']
  exact base.mul_mem hk (base.inv_mem hh)

theorem IsRational.expand {g : PowerSeries ℂ} (hg : IsRational g) (b : ℕ) (hb : b ≠ 0) :
    IsRational (PowerSeries.expand b hb g) := by
  obtain ⟨y, hy⟩ := stable (Nat.pos_of_ne_zero hb) ⟨inc g, hg⟩
  have h : inc (PowerSeries.expand b hb g) = algebraMap base Fr y :=
    (act_inc (Nat.pos_of_ne_zero hb) g).symm.trans hy.symm
  unfold IsRational
  rw [h]
  exact y.property

/-! ### The two-step identity -/

/-- Two steps of `s = I + A s(z²) + B s(z⁶)`: identity (`main:two`). -/
theorem two_steps {R : Type} [CommRing R] (I A B s : PowerSeries R)
    (e : s = I + (A * expand 2 (by decide) s + B * expand 6 (by decide) s)) :
    s = (I + A * expand 2 (by decide) I + B * expand 6 (by decide) I) +
      (A * expand 2 (by decide) A) * expand 4 (by decide) s +
      (A * expand 2 (by decide) B + B * expand 6 (by decide) A) * expand 12 (by decide) s +
      (B * expand 6 (by decide) B) * expand 36 (by decide) s := by
  have m22 : expand 2 (by decide) (expand 2 (by decide) s) = expand 4 (by decide) s :=
    (expand_mul 2 (by decide) 2 (by decide) s).symm
  have m26 : expand 2 (by decide) (expand 6 (by decide) s) = expand 12 (by decide) s :=
    (expand_mul 2 (by decide) 6 (by decide) s).symm
  have m62 : expand 6 (by decide) (expand 2 (by decide) s) = expand 12 (by decide) s :=
    (expand_mul 6 (by decide) 2 (by decide) s).symm
  have m66 : expand 6 (by decide) (expand 6 (by decide) s) = expand 36 (by decide) s :=
    (expand_mul 6 (by decide) 6 (by decide) s).symm
  have h2 := congrArg (expand 2 (by decide)) e
  have h6 := congrArg (expand 6 (by decide)) e
  rw [map_add, map_add, map_mul, map_mul, m22, m26] at h2
  rw [map_add, map_add, map_mul, map_mul, m62, m66] at h6
  linear_combination e + A * h2 + B * h6

/-! ### The independence -/

variable {K L C : Type} [Field K] [CharZero K] [NormedField L] [Field C] [IsAlgClosed C] [CharP C 3]
    [NormedAlgebra ℚ_[3] L] [Algebra (ZMod 3) C] [Algebra.IsAlgebraic (ZMod 3) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[3] L] [Algebra K ℂ]

include C in
/-- `F(z⁴), F(z¹²), F(z³⁶)` are algebraically independent over `ℂ(z)`: labels `1, 3, 9` in `x = z⁴`.
Uses: OpenAI library. -/
theorem coordinates_independent (j : K →+* L) (f : PowerSeries K) (hf : Eqn f) :
    AlgebraicIndependent base
      ![inc (expand 4 (by decide) (PowerSeries.map (algebraMap K ℂ) f)),
        inc (expand 12 (by decide) (PowerSeries.map (algebraMap K ℂ) f)),
        inc (expand 36 (by decide) (PowerSeries.map (algebraMap K ℂ) f))] := by
  let F : ∀ b : Block (II177.nodes (I := Unit) (node K)), Unit → Germ K := fun b g =>
    (II107.unique coupled b.1 b.2.val g (by decide)).exists.choose
  have sol : ∀ b g, solves coupled b.1 b.2.val g (F b g) := fun b g =>
    (II107.unique coupled b.1 b.2.val g (by decide)).exists.choose_spec
  let b0 : Block (II177.nodes (I := Unit) (node K)) := ⟨(), ⟨node K, rfl⟩⟩
  have E : II105.hassePair 0 0 (F b0 ()) = f := by
    have h := ofSolves coupled () () (node K) (by decide) rfl rfl rfl (F b0 ()) (sol b0 ())
    rw [short, long] at h
    exact scalar_unique _ _ _ (by decide) _ _ _ _ h hf
  have T := II266.terminal (C := C) coupled j (II177.nodes (node K)) F (by decide) (by decide)
    (prop28 coupled (by decide) (by decide) (easy C))
    (fun i x hx => by rw [Set.mem_singleton_iff.mp hx]; exact allowed j) sol b0 () 2
  have ind := T.comp (![⟨1, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩] : Fin 3 → II266.lab 2) (by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (congrArg Subtype.val h) (by decide))
  have at0 (g : PowerSeries ℂ) (n : ℕ) (hn : 0 < n) : atN g n = inc (expand n hn.ne' g) :=
    dite_eq_left hn
  convert ind using 1
  funext a
  fin_cases a
  · exact (congrArg (fun g => inc (expand 4 (by decide) (PowerSeries.map (algebraMap K ℂ) g))) E.symm).trans
      (at0 _ 4 (by decide)).symm
  · exact (congrArg (fun g => inc (expand 12 (by decide) (PowerSeries.map (algebraMap K ℂ) g))) E.symm).trans
      (at0 _ 12 (by decide)).symm
  · exact (congrArg (fun g => inc (expand 36 (by decide) (PowerSeries.map (algebraMap K ℂ) g))) E.symm).trans
      (at0 _ 36 (by decide)).symm

include C in
/-- **Article II, Section 5.1 (worked example).** `F(z), F(z⁴), F(z³⁶)` are algebraically independent over
`ℂ(z)`. Uses: OpenAI library. -/
theorem functions_independent (j : K →+* L) (f : PowerSeries K) (hf : Eqn f) :
    AlgebraicIndependent base
      ![inc (PowerSeries.map (algebraMap K ℂ) f),
        inc (expand 4 (by decide) (PowerSeries.map (algebraMap K ℂ) f)),
        inc (expand 36 (by decide) (PowerSeries.map (algebraMap K ℂ) f))] := by
  have ind := coordinates_independent (C := C) j f hf
  set s := PowerSeries.map (algebraMap K ℂ) f with hs
  let τ : ℂ := algebraMap K ℂ (224 / 79)
  let A : PowerSeries ℂ := 1 + PowerSeries.C τ * X
  let B : PowerSeries ℂ := 1 + PowerSeries.C 1 * X
  let I : PowerSeries ℂ := PowerSeries.map (algebraMap K ℂ) (X * ((1 - X) ^ 1)⁻¹)
  have eA : PowerSeries.map (algebraMap K ℂ)
      ((1 + Polynomial.C (224 / 79) * Polynomial.X : Polynomial K).toPowerSeries) = A := by
    simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
      map_add, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, A, τ]
  have eB : PowerSeries.map (algebraMap K ℂ) ((1 + Polynomial.X : Polynomial K).toPowerSeries) = B := by
    simp only [Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
      map_add, map_one, one_mul, PowerSeries.map_X, B]
  have eq : s = I + (A * expand 2 (by decide) s + B * expand 6 (by decide) s) := by
    have h := congrArg (PowerSeries.map (algebraMap K ℂ)) hf.2
    rw [map_add, map_add, map_mul _ (Polynomial.toPowerSeries _), map_mul _ (Polynomial.toPowerSeries _), eA, eB,
      PowerSeries.map_expand, PowerSeries.map_expand] at h
    exact h
  have two := two_steps I A B s eq
  have rA : IsRational A := isRational_one_add τ
  have rB : IsRational B := isRational_one_add 1
  have rI : IsRational I := by
    have e : I * (1 + PowerSeries.C (-1) * X) = X := by
      have h : (X * ((1 - X) ^ 1)⁻¹ : PowerSeries K) * (1 - X) = X := by
        rw [pow_one, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), mul_one]
      have h1 := congrArg (PowerSeries.map (algebraMap K ℂ)) h
      rw [map_mul, map_sub, map_one, PowerSeries.map_X] at h1
      rw [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg]
      exact h1
    refine IsRational.of_mul (isRational_one_add (-1)) isRational_X ?_ e
    intro h
    simpa using congrArg PowerSeries.constantCoeff h
  have rr := (rI.add (rA.mul (rI.expand 2 (by decide)))).add (rB.mul (rI.expand 6 (by decide)))
  have rp := rA.mul (rA.expand 2 (by decide))
  have rc := (rA.mul (rB.expand 2 (by decide))).add (rB.mul (rA.expand 6 (by decide)))
  have rd := rB.mul (rB.expand 6 (by decide))
  let r : base := ⟨_, rr⟩
  let p : base := ⟨_, rp⟩
  let c : base := ⟨_, rc⟩
  let d : base := ⟨_, rd⟩
  have c0 : c ≠ 0 := by
    intro h
    have h1 := inc_injective ((congrArg Subtype.val h).trans (map_zero inc).symm)
    have h2 := congrArg PowerSeries.constantCoeff h1
    simp only [map_add, map_mul, map_one, PowerSeries.constantCoeff_expand, PowerSeries.constantCoeff_X,
      mul_zero, add_zero, mul_one, map_zero, A, B] at h2
    norm_num at h2
  refine Failing.independent_of_triangular ind _ (![1, 0, 2] : Fin 3 → Fin 3) (![1, 0, 0] : Fin 3 → ℕ)
    (![r, 0, 0] : Fin 3 → base)
    (![Finsupp.single 0 p + Finsupp.single 1 c + Finsupp.single 2 d, Finsupp.single 0 1, Finsupp.single 2 1] :
      Fin 3 → Fin 3 →₀ base) ?_ ?_ ?_
  · intro k
    fin_cases k
    · simpa [Finsupp.single_apply] using c0
    · simp
    · simp
  · intro k k'
    fin_cases k <;> fin_cases k' <;> simp
  · intro k
    fin_cases k
    · have h : inc s = r.val + p.val * inc (expand 4 (by decide) s) + c.val * inc (expand 12 (by decide) s) +
          d.val * inc (expand 36 (by decide) s) := by
        have e := congrArg inc two
        rw [map_add, map_add, map_add, map_mul inc _ (expand 4 (by decide) s),
          map_mul inc _ (expand 12 (by decide) s), map_mul inc _ (expand 36 (by decide) s)] at e
        exact e
      have assoc (x y z w : Fr) : x + y + z + w = x + (y + z + w) := by ring
      change inc s = algebraMap base Fr r + Finsupp.linearCombination base _
        (Finsupp.single 0 p + Finsupp.single 1 c + Finsupp.single 2 d)
      rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]
      exact h.trans (assoc _ _ _ _)
    · simp [Finsupp.linearCombination_single]
    · simp [Finsupp.linearCombination_single]

end CandidateII.Joint.Worked
