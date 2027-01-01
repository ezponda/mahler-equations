import CandidateI.MovedPoints

/-!
# Corollary `movedpoints`(1) with the root of unity in `ℂ_v`

`CandidateI.MovedPoints.movedpoints_one` takes the root as `φ(ξ)` with `ξ ∈ K`. The printed
statement takes a root of unity `ξ` of `ℂ_v`. Every root of unity of a field receiving `K` is
the image of one in `K` (`root_mem_range`): `K` contains `N` distinct `N`th roots of unity
(`exists_primitive`, through `exp(2πi/N)`), their images are `N` distinct roots of `X^N - 1`,
which has at most `N` roots. `movedpoints_one_printed` is part (1) in the printed form.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript MvPolynomial I4Contacto
open scoped Classical

namespace CandidateI.MovedPoints
noncomputable section

variable {S : Alphabet}

/-- `K` has a primitive `N`th root of unity. -/
theorem exists_primitive {N : ℕ} (hN : 0 < N) : ∃ ζ : K, IsPrimitiveRoot ζ N := by
  have h := Complex.isPrimitiveRoot_exp N hN.ne'
  have int : IsIntegral ℚ (Complex.exp (2 * Real.pi * Complex.I / N)) :=
    ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', by
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, h.pow_eq_one,
        sub_self]⟩
  let ζ : K :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / N), (mem_algebraicClosure_iff' (F := ℚ)).2 int⟩
  have hζ : embed ζ = Complex.exp (2 * Real.pi * Complex.I / N) := rfl
  refine ⟨ζ, (IsPrimitiveRoot.map_iff_of_injective embed.injective).1 ?_⟩
  rw [hζ]
  exact h

/-- A field has at most `N` roots of `X^N = 1`. -/
theorem card_nthRootsFinset_le {F : Type*} [Field F] (N : ℕ) :
    (Polynomial.nthRootsFinset N (1 : F)).card ≤ N := by
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots N 1)

/-- Every `N`th root of unity of a field receiving `K` is the image of one in `K`. -/
theorem root_mem_range {F : Type*} [Field F] (φ : K →+* F) {N : ℕ} (hN : 0 < N) {x : F}
    (hx : x ^ N = 1) : ∃ ξ : K, ξ ^ N = 1 ∧ φ ξ = x := by
  obtain ⟨ζ, hζ⟩ := exists_primitive hN
  let img := (Polynomial.nthRootsFinset N (1 : K)).map ⟨φ, φ.injective⟩
  have sub : img ⊆ Polynomial.nthRootsFinset N (1 : F) := by
    intro y hy
    obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_map.1 hy
    exact Polynomial.map_mem_nthRootsFinset_one hξ φ
  have eq : img = Polynomial.nthRootsFinset N (1 : F) := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_map, hζ.card_nthRootsFinset]
    exact card_nthRootsFinset_le N
  have hx' : x ∈ img := by
    rw [eq, Polynomial.mem_nthRootsFinset hN]
    exact hx
  obtain ⟨ξ, hξ, e⟩ := Finset.mem_map.1 hx'
  exact ⟨ξ, (Polynomial.mem_nthRootsFinset hN 1).1 hξ, e⟩

/-- **Corollary `movedpoints`(1)**, the root of unity taken in the evaluation field `ℂ_v`:
if a continuous ring endomorphism `σ` of `ℂ_v` satisfies `σ(β) = ξβ` with `ξ ≠ 1`,
`ξ^{p^e} = 1`, `p ∈ S`, then `f(β)` is transcendental over `ℚ` (rational coefficients). -/
theorem movedpoints_one_printed {E : Type} [Field E] [NumberField E] (hs : PrimeSet S)
    (p q r : S) (hS : ∀ j : S, j = p ∨ j = q ∨ j = r) (hpq : p ≠ q) {ι : Type} [Fintype ι]
    (a k : ι → ℕ) (ha : ∀ i, 0 < a i) (hinj : Function.Injective fun i => (a i, k i))
    (F : ι → Series) (hz : ∀ i, PowerSeries.constantCoeff (F i) = 0)
    (hF : ∀ i, applyOp S ((1 - ∑ s : S, C (1 : K) * X s) ^ a i) (F i) = RotDiffTwo.geom)
    (c : ι → ℚ) (hc : ∃ i, c i ≠ 0) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v)
    (σ : I4Descenso.evaluationField v →+* I4Descenso.evaluationField v) (hσ : Continuous σ)
    {β : K} (nz : β ≠ 0) (lt : ‖φ β‖ < 1) (e : ℕ) {ξ : I4Descenso.evaluationField v}
    (hξ : ξ ^ (p.val ^ e) = 1) (hξ1 : ξ ≠ 1) (hσβ : σ (φ β) = ξ * φ β) :
    letI : CharZero (I4Descenso.evaluationField v) := charZero_of_injective_ringHom φ.injective
    Transcendental ℚ (values51 φ β (fun _ : Unit => Moved.comb (fun i => (c i : K)) k F) ()) := by
  obtain ⟨ξ₀, h0, rfl⟩ := root_mem_range φ (pow_pos (hs _ p.property).pos e) hξ
  exact movedpoints_one hs p q r hS hpq a k ha hinj F hz hF c hc v φ σ hσ nz lt e h0
    (fun h => hξ1 (by rw [h, map_one])) hσβ

end

end CandidateI.MovedPoints
