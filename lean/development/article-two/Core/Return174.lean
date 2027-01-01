import Core.Curve174
import Core.ThreeBridgeFinal174
import Core.Return170
namespace II174
open II106 II108 II150 II155 A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]

theorem curve174 (hq : 2 ≤ q) (unitq : (q:C) ≠ 0) : Curve C q := by
  intro x y hx alg σ move stable
  obtain ⟨e,ξ,t,ep,cop,pow,act,_,gen⟩ := Orbit.curve x y hx σ move stable hq unitq
  exact ⟨e,ξ,t,ep,cop,pow,act,gen⟩

variable [CharP C l]
theorem prop21 (t : Data l q I G) (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (test : II106.tests C t) (w : Setup C q) : Local21 t w.world :=
  criterion t w cop test (curve174 hq (by
    rw [Ne,CharP.cast_eq_zero_iff C l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm))

variable [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
theorem cor174 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (tests : II106.tests C t) (s : Setup C q)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t))) : Cor312 q N F :=
  II170.cor170 t j N F hq c tests s (prop21 t hq c tests s) nodes sol hK hU hL

variable [Algebra K ℂ] [∀ i, Nonempty (G i)]
theorem main174 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hU : ∀ t, HilbertUpperStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t))) :
    Main t N C L j α :=
  II170.main170 t N j α hK hU hL (prop21 t)
end II174
