import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.Run102

/-! Corollary 2.6 (homogeneous lifting) of an earlier edition of Article I, from the
presentation and common denominator of Corollary 2.5. -/

open ArticleI MvPolynomial
open scoped Classical Polynomial
noncomputable section
namespace I4Base.Run102

/-- The polynomial `P(1, X)`. -/
def dehomogenize {I R : Type} [CommSemiring R] (P : MvPolynomial (Option I) R) : MvPolynomial I R :=
  eval₂ C (fun j => j.elim 1 X) P

/-- Corollary 2.6. Under a hypothesis of Theorem A at `a`, every homogeneous `P` with
`P(1, f(a)) = 0` has a lift `Q` with polynomial coefficients in `z`, homogeneous of the
same degree, with `Q(z,1,f(z)) = 0` and `Q(a, X) = P`. -/
theorem homogeneousLifting [ExternalInput.Evertse] {I : Type} [Fintype I] (opening : OpeningTheorem)
    (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i))
    (a : K) (ha : InDisc a) (allowed : OpeningCases f a ∨ ∃ e, printedMark a e)
    (P : MvPolynomial (Option I) K) (d : ℕ) (hom : P.IsHomogeneous d)
    (rel : eval₂Hom embed (fun j => j.elim 1 (fun i => Disc.value embed (f i) (embed a))) P = 0) :
    ∃ Q : MvPolynomial (Option I) K[X], Q.IsHomogeneous d ∧
      MvPolynomial.map (Polynomial.evalRingHom a) Q = P ∧
      eval₂Hom (Polynomial.coeToPowerSeries.algHom K).toRingHom (fun j => j.elim 1 f) Q = 0 := by
  obtain ⟨J,inst,B,lifts⟩ := uniformLiftingAtOpeningOrMark opening f hf
  let _ : Fintype J := inst
  obtain ⟨D,n,clear⟩ := Disc.commonDenominator embed B.r
  let π := Disc.point embed a ha.2
  let ι := algebraMap K[X] (Disc.Regular embed)
  let lam : K := (D : K[X]).eval a
  have lamnz : lam ≠ 0 := by
    intro z
    apply D.property (embed a) ha.2
    rw [Polynomial.eval₂_at_apply, show (D : K[X]).eval a = 0 from z, map_zero]
  let T : I → K[X] := fun i => (D : K[X]) * Polynomial.C (π (B.r i)) - n i
  let g : Option I → MvPolynomial (Option I) K[X] := fun j =>
    j.elim (C (D : K[X]) * X none) (fun i => C (D : K[X]) * X (some i) + C (T i) * X none)
  let κ : K →+* MvPolynomial (Option I) K[X] := C.comp Polynomial.C
  refine ⟨C (Polynomial.C (lam⁻¹ ^ d)) * eval₂ κ g P, ?_, ?_, ?_⟩
  · have hg : ∀ j, (g j).IsHomogeneous 1 := by
      rintro (_ | i)
      · exact isHomogeneous_C_mul_X _ _
      · exact (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)
    have h := hom.eval₂ κ g (fun r => isHomogeneous_C _ _) hg
    rw [one_mul] at h
    exact h.C_mul _
  · -- the specialization at `a`
    let μ := MvPolynomial.map (σ := Option I) (Polynomial.evalRingHom a)
    have clearAt (i : I) : (n i).eval a = lam * π (B.r i) := by
      have h := congrArg π (clear i)
      rw [map_mul] at h
      change π (ι (D : K[X])) * π (B.r i) = π (ι (n i)) at h
      rw [Disc.point_poly, Disc.point_poly] at h
      exact h.symm
    have coeffs : μ.comp κ = C := by
      ext r
      simp [μ, κ]
    have vars : μ ∘ g = fun j => C lam * X j := by
      funext j
      cases j with
      | none => simp [μ, g, lam]
      | some i =>
        simp only [Function.comp_apply, g, Option.elim_some, μ, map_add, map_mul, map_C, map_X,
          Polynomial.coe_evalRingHom]
        rw [show Polynomial.eval a (T i) = 0 by
          simp only [T, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, clearAt]
          ring]
        simp [lam]
    change μ (C (Polynomial.C (lam⁻¹ ^ d)) * eval₂ κ g P) = P
    rw [map_mul, eval₂_comp_left, coeffs, vars, eval₂_scale hom, eval₂_eta]
    simp only [μ, map_C, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ lamnz, one_pow, map_one,
      one_mul]
  · -- the vanishing at `z`
    let ψ : K[X] →+* Series := (Polynomial.coeToPowerSeries.algHom (R := K) K).toRingHom
    let σ := (Disc.series embed).toRingHom
    have σι : σ.comp ι = ψ := RingHom.ext fun p => by
      change Disc.series embed (algebraMap K[X] (Disc.Regular embed) p) =
        Polynomial.coeToPowerSeries.algHom K p
      rw [Disc.series_poly, Polynomial.coeToPowerSeries.algHom_apply, Algebra.algebraMap_self,
        PowerSeries.map_id, id_eq]
    let ρ : K →+* Series := ψ.comp Polynomial.C
    have σconst : σ.comp (algebraMap K (Disc.Regular embed)) = ρ := by
      rw [show algebraMap K (Disc.Regular embed) = ι.comp Polynomial.C from
        (IsScalarTower.algebraMap_eq K K[X] (Disc.Regular embed))]
      rw [← RingHom.comp_assoc, σι]
    let shift : I → Disc.Regular embed := fun i => algebraMap K (Disc.Regular embed) (π (B.r i)) - B.r i
    let u : I → Series := fun i => f i + σ (shift i)
    have nσ (i : I) : ψ (n i) = ψ (D : K[X]) * σ (B.r i) := by
      have h := congrArg σ (clear i)
      rw [map_mul] at h
      rw [← σι] at *
      exact h.symm
    let k := eval₂Hom ψ (fun j => j.elim 1 f : Option I → Series)
    have kcoeffs : k.comp κ = ρ := by
      ext r
      simp [k, κ, ρ]
    have kvars : k ∘ g = fun j => ψ (D : K[X]) * j.elim 1 u := by
      funext j
      cases j with
      | none => simp [k, g]
      | some i =>
        simp only [Function.comp_apply, g, Option.elim_some, k, map_add, map_mul, eval₂Hom_C,
          eval₂Hom_X', Option.elim_none, mul_one, u]
        simp only [T, map_sub, map_mul, nσ, shift]
        rw [show ψ (Polynomial.C (π (B.r i))) = σ (algebraMap K (Disc.Regular embed) (π (B.r i))) from
          (congrArg (fun h : K →+* Series => h (π (B.r i))) σconst).symm]
        ring
    -- the dehomogenized relation and its lift
    let p := dehomogenize P
    have pval : eval₂ ρ u p = eval₂ ρ (fun j => j.elim 1 u) P := by
      let k' := eval₂Hom ρ u
      change k' (eval₂ C (fun j => j.elim 1 X) P) = _
      rw [eval₂_comp_left]
      congr 1
      · ext r; simp [k']
      · funext j; cases j <;> simp [k']
    have lifted : eval₂ ρ u p = 0 := by
      by_cases pz : p = 0
      · rw [pz, eval₂_zero]
      have prel : eval₂Hom embed (fun i => Disc.value embed (f i) (embed a)) p = 0 := by
        change eval₂Hom embed _ (eval₂ C (fun j => j.elim 1 X) P) = 0
        rw [eval₂_comp_left, ← rel, coe_eval₂Hom]
        congr 1
        · ext r; simp
        · funext j; cases j <;> simp
      obtain ⟨_,_,_,zero⟩ := lifts a ha allowed p pz prel
      rw [aeval_def, eval₂_comp_left, coe_eval₂Hom] at zero
      rw [← zero]
      congr 1
      · refine RingHom.ext fun r => ?_
        change ρ r = (eval₂Hom (Disc.series embed).toRingHom f)
          (algebraMap K (MvPolynomial I (Disc.Regular embed)) r)
        rw [MvPolynomial.algebraMap_apply, eval₂Hom_C, ← σconst]
        rfl
      · funext i
        simp [u, shift, σ, π]
    change k (C (Polynomial.C (lam⁻¹ ^ d)) * eval₂ κ g P) = 0
    rw [map_mul, eval₂_comp_left, kcoeffs, kvars, eval₂_scale hom, ← pval, lifted,
      mul_zero, mul_zero]

end I4Base.Run102
