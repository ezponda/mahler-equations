import Core.Window185
import Core.Extension185
import Core.Rational185
import Core.Ordinary185
noncomputable section
namespace II185
open II105 II106 II108 PowerSeries A152
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]
    [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [Algebra K ℂ]
theorem cor52 (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (test : II106.tests C t)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (hK : ∀ t, KollarStatement C (Option (Fin t)))
    (hL : ∀ t, HilbertLowerStatement C (Option (Fin t))) :
    AlgebraicIndependent base (fun z : Index q G N =>
      inc (PowerSeries.map (algebraMap K ℂ) (series F z))) := by
  obtain ⟨w⟩ := II155.setup C hq
  have ct := II182.cor182 t j N F hq c test w nodes sol hK hL
  cases isEmpty_or_nonempty (Index q G N) with
  | inl he => exact algebraicIndependent_empty_type
  | inr ne =>
    apply rationalAI (fun z : Index q G N => PowerSeries.map (algebraMap K ℂ) (series F z))
    convert extendAI _ (joint N F ct ne.some) using 1
    funext a
    cases a <;> simp

omit [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [CharZero K] in
theorem hyper (N : I → Set (K × K)) (F : ∀ b : Block N, G b.1 → Germ K)
    (ai : AlgebraicIndependent base (fun z : Index q G N =>
      inc (PowerSeries.map (algebraMap K ℂ) (series F z)))) (b : Block N) (g : G b.1) :
    AlgebraicIndependent base (fun n : ℕ => inc ((fun f : PowerSeries ℂ => derivative f)^[n]
      (PowerSeries.map (algebraMap K ℂ) (hassePair 0 0 (F b g))))) := by
  apply ordinary
  let e : ℕ → Index q G N := fun n => ⟨⟨b,g,1,n,0,0⟩,one_pos,Nat.coprime_one_left _⟩
  have inj : Function.Injective e := fun _ _ he =>
    congrArg (fun z : Index q G N => z.val.2.2.2.1) he
  convert ai.comp e inj using 1
  funext n
  change inc _ = inc (PowerSeries.map (algebraMap K ℂ) (PowerSeries.expand 1 one_ne_zero
    (theta^[n] (hassePair 0 0 (F b g)))))
  rw [PowerSeries.expand_one]
  congr 1
  ext m
  simp [coeff_theta_iterate]
end II185
