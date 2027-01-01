import ArticleOne.I4DescensoBands
import ArticleOne.I4DescensoRelations
namespace I4Descenso.Bands
open MvPolynomial Real Filter
variable {V I : Type*} [Fintype V] {E : V → Type*} [∀ v, NormedField (E v)] [∀ v, CharZero (E v)]
theorem independent (K : Type*) [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    (φ : ∀ v, K →+* E v) (y : ∀ v, I → E v) (rank : ℝ → ℝ → Prop)
    (H : MvPolynomial I ℤ → ℝ) (B : ℝ) (bp : 1 < B)
    (band : ∀ᶠ t : ℝ in atTop, rank t (t^B))
    (steps : ∀ D : ℕ, 0 < D → ∃ (C : ℕ) (η ε T₀ : ℝ), 0 < η ∧ η ≤ 4 ∧ 0 < ε ∧
      ∀ T U L P, Ready rank η ε T₀ D C T U (H P) L → P ≠ 0 → P.totalDegree ≤ D →
        ∃ v, 0 < ‖aeval (y v) (MvPolynomial.map (Int.castRingHom ℚ) P)‖) :
    ∃ v, let _ := (φ v).toAlgebra
         AlgebraicIndependent K (y v) := by
  apply Relations.embedded K φ y
  intro P nz
  obtain ⟨C,η,ε,T₀,hp,hm,ep,step⟩ := steps (P.totalDegree+1) (Nat.succ_pos _)
  obtain ⟨_,T,U,L,_,ready⟩ := (fixedHeight rank B T₀ (H P) (P.totalDegree+1) C hp hm ep bp band).exists
  obtain ⟨v,pos⟩ := step T U L P ready nz (Nat.le_succ _)
  exact ⟨v,norm_pos_iff.mp pos⟩
end I4Descenso.Bands
