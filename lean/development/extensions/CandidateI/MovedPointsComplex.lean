import CandidateI.MovedPointsRoots

/-!
# Corollary `movedpoints`(3): the complex embedding

Part (3) from part (1) (`movedpoints_one_printed`) at the complex place `Sum.inl w` of `ℚ`,
whose evaluation field is `ℂ`: `embed` is the embedding, `σ` is complex conjugation and
`ξ = conj(β)/β`. The value is the complex sum `y` of `f` at `β`; `transcendental_congr` passes
between the two (equal) `ℚ`-algebra structures of `ℂ`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial Finset I4Contacto
open scoped Classical

namespace CandidateI.MovedPoints
noncomputable section

variable {S : Alphabet}

/-! ### Part (3) -/

/-- Transcendence over `ℚ` does not depend on the `ℚ`-algebra structure. -/
theorem transcendental_congr {F : Type*} [Ring F] (A B : Algebra ℚ F) {y : F}
    (h : @Transcendental ℚ F _ _ A y) : @Transcendental ℚ F _ _ B y := by
  rwa [Subsingleton.elim B A]

/-- **Corollary `movedpoints`(3).** In the complex embedding: if `β ∈ K`, `0 < |β| < 1` and
`conj(β)/β ≠ 1` is a root of unity of order dividing `p^e`, `p ∈ S`, then the sum `y` of `f`
at `β` is transcendental over `ℚ`. -/
theorem movedpoints_three (hs : PrimeSet S) (p q r : S)
    (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hpq : p ≠ q) {ι : Type} [Fintype ι]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (c : ι → ℚ) (hc : ∃ i, c i ≠ 0) {β : K} (nz : β ≠ 0) (lt : ‖embed β‖ < 1) (e : ℕ)
    (hrot : (starRingEnd ℂ (embed β) / embed β) ^ (p.val ^ e) = 1)
    (hne : starRingEnd ℂ (embed β) / embed β ≠ 1) {y : ℂ}
    (hy : HasSum (term (Moved.comb (fun i => (c i : K)) k F) (embed β)) y) :
    Transcendental ℚ y := by
  have hβ : embed β ≠ 0 := (map_ne_zero embed).2 nz
  let w : NumberField.InfinitePlace ℚ := NumberField.InfinitePlace.mk (Rat.castHom ℂ)
  let φ : K →+* I4Descenso.evaluationField (Sum.inl w) := embed
  let σ : I4Descenso.evaluationField (Sum.inl w) →+* I4Descenso.evaluationField (Sum.inl w) :=
    starRingEnd ℂ
  let ξ : I4Descenso.evaluationField (Sum.inl w) := starRingEnd ℂ (embed β) / embed β
  have hσ : Continuous σ := Complex.continuous_conj
  have lt' : ‖φ β‖ < 1 := lt
  have hξ : ξ ^ (p.val ^ e) = 1 := hrot
  have hξ1 : ξ ≠ 1 := hne
  have hσβ : σ (φ β) = ξ * φ β := by
    show starRingEnd ℂ (embed β) = starRingEnd ℂ (embed β) / embed β * embed β
    rw [div_mul_cancel₀ _ hβ]
  have main := movedpoints_one_printed (E := ℚ) hs p q r hS hpq a k ha hinj F hz hF c hc
    (Sum.inl w) φ σ hσ nz lt' e hξ hξ1 hσβ
  have sol : SolutionOn S (Moved.comb (fun i => (c i : K)) k F) := by
    have hA : ∀ i, AllowedRHS
        (applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i)) := by
      intro i
      rw [show applyOp S ((1 - ∑ s : S, C ((fun _ : S => (1 : K)) s) * X s) ^ a i) (F i) =
        RotDiffTwo.geom from hF i]
      exact RotDiff.allowed_geom
    exact solution_comb hs (fun _ => 1) a k (fun i => (c i : K)) F hz hA
  have hv : HasSum (term (Moved.comb (fun i => (c i : K)) k F) (embed β))
      (values51 (F := ℂ) embed β (fun _ : Unit => Moved.comb (fun i => (c i : K)) k F) ()) :=
    hasValues51 hs (fun _ : Unit => sol) embed lt ()
  rw [hy.unique hv]
  exact transcendental_congr _ _ main

end

end CandidateI.MovedPoints
