import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoBandRank
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D : ℕ} {ρ δ m η : ℝ}

def logBand (S : Alphabet) (T U : ℝ) (Q : ℕ) :=
  0 < Q ∧ Q.primeFactors ⊆ S ∧ T ≤ log Q ∧ log Q ≤ U

theorem printedDetection [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) :
    ∃ (J : ℕ) (cat : Catalogue S (A.columns.poles D) (boxes S J)),
      ∀ᶠ T : ℝ in atTop, ∀ U : ℝ, A.bandRank (logBand S T U) →
      ∀ (P : MvPolynomial I ℤ) (d : ℕ), P.totalDegree = d+1 → P.totalDegree ≤ D →
      ∃ Q, logBand S T U Q ∧ ∃ (M : Mesh S J Q δ ρ m) (u : ℕ),
        0 < u ∧ (u:ℝ) ≤ 2*(Q:ℝ)^ρ ∧
        let x := u*Q
        let Pq := MvPolynomial.map (Int.castRingHom ℚ) P
        let R := Tx x (M.filterSide cat true) (M.plus A.columns) Pq
        Copies x (widthAt η Q)
          ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input A.columns) Pq)
          (PowerSeries.C (PowerSeries.coeff 0 (M.filterSide cat false)) *
            MvPolynomial.aeval (input A.columns) R) ∧ R ≠ 0 ∧ R.totalDegree = d := by
  obtain ⟨J,cat,q₀,step⟩ := detection hs h dp A.typed
  refine ⟨J,cat,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually_ge_atTop (q₀:ℝ)] with T big
  intro U rank P d deg le
  have large (Q : ℕ) (mem : logBand S T U Q) : q₀ ≤ Q ∧ Q.primeFactors ⊆ S := by
    have q : (0:ℝ) < Q := by exact_mod_cast mem.1
    have bound := big.trans (exp_le_exp.mpr mem.2.2.1)
    rw [exp_log q] at bound
    exact ⟨Nat.cast_le.mp bound,mem.2.1⟩
  have eq : (MvPolynomial.map (Int.castRingHom ℚ) P).totalDegree = P.totalDegree := by
    unfold totalDegree
    rw [MvPolynomial.support_map_of_injective P (show Function.Injective (Int.castRingHom ℚ)
      from fun a b eq => Int.cast_injective (α := ℚ) eq)]
  exact step _ large (A.rank _ rank) _ d (eq.trans deg) (eq.le.trans le)
end
end I4Descenso
