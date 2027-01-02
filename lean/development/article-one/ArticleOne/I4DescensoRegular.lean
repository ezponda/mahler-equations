import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoTrace
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D : ℕ} {ρ δ m η : ℝ}

theorem regularWindow [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (L : Columns S I) (N K₀ F : ℕ) [NeZero N] :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)),
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∃ (M : Mesh S J Q δ ρ m) (G : Nodes M cat I N K₀ F),
      ∀ (P : MP I) (d : ℕ), P.totalDegree = d+1 → P.totalDegree ≤ D →
      ∀ (f : ℕ) [NeZero f], f ∣ N →
      ∀ (i : (chosenSeeds f).I) (k : Fin (K₀+1)) (c : I → ℚ),
      (∀ r, pderiv r (homogeneousComponent (d+1) P) ≠ 0 → SampleSum G i k (G.read L r) (c r)) →
      gradient c (homogeneousComponent (d+1) P) ≠ 0 →
      ∃ a j, let x := G.u a j*Q
             let R := Tx x (M.filterSide cat true) (M.plus L) P
             Copies x (widthAt η Q)
               ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input L) P)
               (PowerSeries.C (PowerSeries.coeff 0 (M.filterSide cat false)) *
                 MvPolynomial.aeval (input L) R) ∧ R ≠ 0 ∧ R.totalDegree = d := by
  obtain ⟨J,cat,win⟩ := printedWindow hs h dp L
  refine ⟨J,cat,?_⟩
  filter_upwards [win,nodes (I := I) hs h cat N K₀ F,ceiling hs h cat] with Q window grid small
  intro sm
  obtain ⟨M,_,copies⟩ := window sm
  obtain ⟨G⟩ := grid M
  refine ⟨M,G,?_⟩
  intro P d deg le f inst hf i k c formula active
  obtain ⟨a,j,nonzero⟩ := readGradient G hf i k L _ c formula active
  obtain ⟨low,high⟩ := G.bounds a j
  have pos : 0 < G.u a j := by exact_mod_cast (zero_lt_one.trans_le (G.large.trans low))
  have zero : PowerSeries.coeff (G.u a j*Q) (M.filterSide cat true) = 0 := by
    by_contra nz
    have lt := small M _ nz
    rw [Nat.cast_mul] at lt
    exact lt.not_ge (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _))
  exact ⟨a,j,copies _ pos high P le,detect P _ d _ _ deg zero nonzero⟩
end
end I4Descenso
