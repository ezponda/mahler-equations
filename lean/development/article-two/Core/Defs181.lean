import Core.Return180
noncomputable section
namespace II181
open II106
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))
variable (Ω : Type) [NormedField Ω] [Algebra K Ω]
def valAt (α : K) (F : ∀ b : Block N, G b.1 → Germ K) (H : ℕ) (z : Index q G N) : Ω :=
  let (g,n,j,r,s) := z.val.2
  let f := II105.theta^[j] (II105.hassePair r s (F z.val.1 g))
  ∑' k : ℕ, algebraMap K Ω (PowerSeries.coeff k f) * (algebraMap K Ω α)^(q^H*n*k)

def Main (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [NormedField L] [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L]
    [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [∀ i, Nonempty (G i)] (j : K →+* L) (α : K) : Prop :=
  2 ≤ q → Nat.Coprime q l → tests C t →
  0 < ‖algebraMap K Ω α‖ → ‖algebraMap K Ω α‖ < 1 →
  (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
  ∀ F : ∀ b : Block N, G b.1 → Germ K,
  (∀ b g, solves t b.1 b.2.val g (F b g)) →
  let V := II181.valAt (q := q) N Ω α F
  ((∀ b, pivot t N α 0 b) → AlgebraicIndependent K (V 0)) ∧
  ∀ m : ℕ, ∀ z : Fin m → Index q G N, ∀ level : Fin m → ℕ,
    let ok := fun H => ∀ i, level i ≤ H ∧ pivot t N α H (z i).val.1
    let u := fun i => V (level i) (z i)
    (∃ H, ok H) ∧ ∀ H, ok H →
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        (∀ a, ∃ i, (e a).val.1 = (z i).val.1) ∧
        (∀ i, let R := II105.advance (row t N α) (level i) (z i) (H-level i)
              b i = R.1 ∧ (∀ a, M i a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        II105.AffineFormula M b u (V H ∘ e) ∧ II105.RankFormula M b u
end II181
