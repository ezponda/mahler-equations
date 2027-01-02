import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoDetectE
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Filter Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I]
  {D : ℕ} {ρ δ m η : ℝ}

open MvPolynomial in
theorem stepE [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (L : Columns S I) :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)),
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∃ M : Mesh S J Q δ ρ m,
      ∀ (P : MP I) (d : ℕ), P.totalDegree = d+1 → P.totalDegree ≤ D →
      (∀ i, L.f i ≠ 0 → pderiv i (homogeneousComponent (d+1) P) = 0) →
      (∑ i ∈ univ.filter (fun i => L.f i = 0),
        L.psi i Q 1 • pderiv i (homogeneousComponent (d+1) P)) ≠ 0 →
      let R := Tx Q (M.filterSide cat true) (M.plus L) P
      Copies Q (widthAt η Q)
          ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input L) P)
          (PowerSeries.C (PowerSeries.coeff 0 (M.filterSide cat false)) *
            MvPolynomial.aeval (input L) R) ∧ R ≠ 0 ∧ R.totalDegree = d := by
  obtain ⟨J,cat,win⟩ := printedWindow hs h dp L
  refine ⟨J,cat,?_⟩
  filter_upwards [win,detectE hs h cat L,eventually_ge_atTop (1:ℕ)] with Q window drop large
  intro sm
  obtain ⟨M,_,copies⟩ := window sm
  refine ⟨M,?_⟩
  intro P d deg le inactive active
  have q : 1 ≤ (Q:ℝ)^ρ := Real.one_le_rpow (by exact_mod_cast large) h.positive.le
  have w := copies 1 (by decide) (by norm_num; linarith) P le
  rw [one_mul] at w
  exact ⟨w,drop sm M P d deg inactive active⟩

end
end I4Descenso
