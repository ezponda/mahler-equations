import Core.Height
noncomputable section
namespace II109
open II105 II106 II107 II108
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K]
theorem main109 (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]
    [IsAlgClosure ℚ_[l] L] [IsAlgClosed K] [∀ i, Nonempty (G i)]
    (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (a : E) σ s Z,
      ArithmeticCriterion q a σ s Z)
    (contact : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) → Cor312 q N F) :
    Main t N C L j α := by
  exact conditionalMain C L t N j α criterion height contact
