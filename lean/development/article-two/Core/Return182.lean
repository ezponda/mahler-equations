import AppendixA.HilbertUpper.Upper
import Core.Return181
import Core.Return178
namespace II182
open II106 II108 II150 II155 A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]

theorem upper (C : Type) [Field C] [IsAlgClosed C] (t : ℕ) :
    HilbertUpperStatement C (Option (Fin t)) :=
  A173.hilbertUpper C _

variable [CharP C l]
variable [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
theorem cor182 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (tests : II106.tests C t) (s : Setup C q)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t))) : Cor312 q N F :=
  II174.cor174 t j N F hq c tests s nodes sol hK (upper C) hL

variable [∀ i, Nonempty (G i)]
variable {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
include p in
theorem finite182 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t))) :
    II181.Main t N Ω C L j α :=
  II181.finiteMain (p:=p) t N j α hK (upper C) hL

variable [Algebra K ℂ]
theorem main182 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t))) :
    Main t N C L j α :=
  II174.main174 t N j α hK (upper C) hL
end II182
