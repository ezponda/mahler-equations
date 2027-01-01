import AppendixA.Main
import Core.Apps187
import Core.Return185
import Core.Places183
import Core.Return175
import Core.Return178
namespace II204
open II106 II108 II150 II155 A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]

theorem provider : A1 C := A192.estimate
variable [CharP C l]
variable [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
theorem cor204 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (tests : II106.tests C t) (s : Setup C q)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    : Cor312 q N F :=
  II169.cor169 t j N F hq c tests s (II174.prop21 t hq c tests s) nodes sol provider

variable [∀ i, Nonempty (G i)]
variable {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
include p in
theorem finite204 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) :
    II181.Main t N Ω C L j α :=
  by
    apply II181.finish t N Ω C L j α (fun E _ _ => II180.criterion (r:=p))
    intro hq hl test ha hz perm f sol
    obtain ⟨w⟩ := II155.setup C hq
    exact II181.build (p:=p) f (II108.activeOfTests t j test perm) hq hl ha hz sol
      (cor204 t j N f hq hl test w perm sol)

variable [Algebra K ℂ]
theorem main204 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) :
    Main t N C L j α :=
  II169.main169 t N j α provider (II174.prop21 t)
end II204
