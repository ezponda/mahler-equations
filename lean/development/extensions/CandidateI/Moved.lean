import CandidateI.RotDiff
import CandidateI.Powers

/-!
# The first step of the proof of Corollary `movedpoints` (Article I)

The proof of Corollary `movedpoints` of Article I (Section `app:moved`) starts:
"By Lemma `rotdiff`, Theorem A(1) applies to the list of the `D_{a_i,k_i,η}`,
and this list has full rank. Hence for every `γ ∈ K^×` and every place with
`|γ|_v < 1` ... `f(ηγ) - f(γ) = Σ_i c_i D_{a_i,k_i,η}(γ)` is transcendental."

This file proves that step at every contracting place, for a three-prime
alphabet `S = {p, q, r}`, **under the hypothesis that `f(ηz) - f(z)` is not a
rational function**. That hypothesis is what part (2) of Lemma `rotdiff` gives
for distinct pairs `(a_i, k_i)` and coefficients `c_i` not all zero; part (2) is
not formalized here.

* `transcendental_value`: Theorem A(1) (`CandidateI.A1.atPlace`) for one series
  whose operator avoids `X_p`: if the series is not rational, its value at a
  contracting place is transcendental over `K`.
* `moved`: the same for `g = f(ηz) - f(z)` with `f = Σ_i c_i θ^{k_i} F_i`,
  where every `F_i` solves `(1 - Σ_s w_s V_s)^{a_i} F_i = R_i` with `R_i`
  admissible; the operator of `g` is the product of the operators given by
  `CandidateI.RotDiff.rotdiff`.

The identification of the value of `g` with `f(ηα) - f(α)` and the deductions
(1), (3) and (4) of the corollary (with `CandidateI.Torsion`) are not done here.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset I4Contacto
open scoped Classical

namespace CandidateI.Moved
noncomputable section

variable {S : Alphabet}

/-- **Theorem A(1) for one series whose operator avoids one prime** of a
three-prime alphabet: if the series is not rational, its value at every
contracting place is transcendental. -/
theorem transcendental_value {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (p q r : S) (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) {g : Series}
    (hz : PowerSeries.constantCoeff g = 0) {N : MvPolynomial S K} (hN0 : N ≠ 0)
    (hNp : ∀ m ∈ N.support, m p = 0) (hN : AllowedRHS (applyOp S N g)) (hg : g ∉ rational)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    Transcendental K (values51 φ α (fun _ : Unit => g) ()) := by
  let _ := φ.toAlgebra
  have hd : Module.finrank ℚ (Width.diffSpace fun _ : Unit => N) ≤ 2 :=
    A1.twoVariables _ q r fun _ m hm j hj => by
      rcases hS j with h | h | h
      · subst h
        exact absurd (hNp m hm) hj
      · exact Or.inl h
      · exact Or.inr h
  have loc := (A1.atPlace (f := fun _ : Unit => g) hs (fun _ => N) (fun _ => hN0) (fun _ => hz)
    (fun _ => hN) hd v φ nz lt).1
  have hker := loc.1.2
  have li : LinearIndependent K (cl ∘ fun _ : Unit => g) := by
    rw [linearIndependent_unique_iff]
    intro h
    exact hg ((Submodule.Quotient.mk_eq_zero rational).mp h)
  rw [Powers.span_generators_eq_bot α li] at hker
  exact (algebraicIndependent_iff_ker_eq_bot.mpr hker).transcendental ()

/-- The combination `f = Σ_i c_i θ^{k_i} F_i`. -/
def comb {ι : Type} [Fintype ι] (c : ι → K) (k : ι → ℕ) (F : ι → Series) : Series :=
  ∑ i, c i • euler (k i) (F i)

theorem rescale_comb {ι : Type} [Fintype ι] (η : K) (c : ι → K) (k : ι → ℕ) (F : ι → Series) :
    PowerSeries.rescale η (comb c k F) - comb c k F =
      ∑ i, c i • (PowerSeries.rescale η (euler (k i) (F i)) - euler (k i) (F i)) := by
  rw [comb, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RotDiff.rescale_smul, smul_sub]

/-- **The first step of the proof of Corollary `movedpoints`**, conditional on the
non-rationality of `f(ηz) - f(z)`, which is Lemma `rotdiff`(2): `CandidateI/Orbits/RotDiffSeveral.lean`. -/
theorem moved {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (w : S → K) {ι : Type} [Fintype ι]
    (a k : ι → ℕ) (c : ι → K) (e : ℕ) {η : K} (hη : η ^ (p.val ^ e) = 1)
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, AllowedRHS (applyOp S ((1 - ∑ s, C (w s) * X s) ^ a i) (F i)))
    (hg : PowerSeries.rescale η (comb c k F) - comb c k F ∉ rational)
    (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) :
    letI := φ.toAlgebra
    Transcendental K
      (values51 φ α (fun _ : Unit => PowerSeries.rescale η (comb c k F) - comb c k F) ()) := by
  choose N hN1 hNp hN using fun i => RotDiff.rotdiff hs p w (a i) (k i) e hη (hz i) (hF i)
  have sol := fun i => RotDiff.rotdiff_solution hs p w (a i) (k i) e hη (hz i) (hF i)
  set D := fun i => PowerSeries.rescale η (euler (k i) (F i)) - euler (k i) (F i) with hD
  set P := ∏ i, N i with hP
  have hP1 : constantCoeff P = 1 := by
    rw [hP, map_prod]
    exact Finset.prod_eq_one fun i _ => hN1 i
  have hP0 : P ≠ 0 := fun h => by
    rw [h, map_zero] at hP1
    exact zero_ne_one hP1
  have hPp : ∀ m ∈ P.support, m p = 0 :=
    RotDiff.good_prod (φ := fun m => m p = 0) rfl
      (fun m m' h h' => by rw [Finsupp.add_apply, h, h']) _ _ fun i _ => hNp i
  have each : ∀ i, AllowedRHS (applyOp S P (D i)) := by
    intro i
    rw [hP, ← Finset.prod_erase_mul _ _ (mem_univ i), opMul hs _ _ (sol i).2.1]
    exact allowedOp hs _ (hN i)
  have hg' : AllowedRHS (applyOp S P (PowerSeries.rescale η (comb c k F) - comb c k F)) := by
    rw [rescale_comb]
    obtain ⟨L, hL⟩ := opLinear hs P
    rw [← hL, map_sum]
    refine seedSpaceAllowed (Submodule.sum_mem _ fun i _ => ?_)
    rw [map_smul, hL]
    exact seedSpace.smul_mem _ (rationalSeedSpace (each i))
  have hz' : PowerSeries.constantCoeff (PowerSeries.rescale η (comb c k F) - comb c k F) = 0 := by
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, sub_self]
  exact transcendental_value hs p q r hS hz' hP0 hPp hg' hg v φ nz lt

end

end CandidateI.Moved
