import Core.Return183
noncomputable section
namespace II183
open II106 II107 II108 Filter A152
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type}
    {L C : Type} [NormedField L] [Field C] [IsAlgClosed C] [CharP C l]
    [Algebra (ZMod l) C]

variable [NormedAlgebra ℚ_[l] L] [IsAlgClosure ℚ_[l] L]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [CompleteSpace Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
include p in
theorem finiteLift (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) (level : Fin m → ℕ) :
    Lifting t N α F z level Ω hq :=
  lifting t N α F z level hq cop hz sol
    (terminalFinite (p:=p) t N j α hK hL hq cop test ha hz perm F sol m z)
theorem cor51 [Algebra K ℂ] (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t)))
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (perm : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (m : ℕ) (z : Fin m → Index q G N) (level : Fin m → ℕ) :
    Lifting t N α F z level ℂ hq :=
  lifting t N α F z level hq cop hz sol
    (terminalInfinite t N j α hK hL hq cop test ha hz perm F sol m z)
end II183
