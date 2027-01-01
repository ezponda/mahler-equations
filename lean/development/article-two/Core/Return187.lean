import AppendixA.HilbertLower.Lower
import Core.Return185
import Core.Places183
import Core.Return175
import Core.Return178
namespace II187
open II106 II108 II150 II155 A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]

abbrev Input (C : Type) [Field C] [IsAlgClosed C] :=
  ∀ t, KollarStatement C (Option (Fin t))
theorem lower (C : Type) [Field C] [IsAlgClosed C] (t : ℕ) :
    HilbertLowerStatement C (Option (Fin t)) := A186.hilbertLower C _
variable [CharP C l]
variable [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
theorem cor187 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (tests : II106.tests C t) (s : Setup C q)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (hK : Input C) : Cor312 q N F :=
  II174.cor174 t j N F hq c tests s nodes sol hK (II182.upper C) (lower C)

variable [∀ i, Nonempty (G i)]
variable {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
include p in
theorem finite187 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : Input C) :
    II181.Main t N Ω C L j α :=
  II181.finiteMain (p:=p) t N j α hK (II182.upper C) (lower C)

variable [Algebra K ℂ]
theorem main187 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : Input C) :
    Main t N C L j α :=
  II174.main174 t N j α hK (II182.upper C) (lower C)
end II187
