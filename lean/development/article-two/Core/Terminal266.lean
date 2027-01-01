import Core.Endo265
noncomputable section
namespace II266
open II185 II265 II106 II108 PowerSeries
theorem dilateAI {ι : Type} (f : ι → PowerSeries ℂ)
    (h : AlgebraicIndependent ℂ (fun u : Option ι => u.elim X f))
    (d : ℕ) (hd : 0 < d) :
    AlgebraicIndependent base (fun u => inc (expand d hd.ne' (f u))) := by
  apply rationalAI
  have inj' : Function.Injective (expand (R:=ℂ) d hd.ne') := by
    intro x y e
    exact inj hd (show inc (expand d hd.ne' x) = inc (expand d hd.ne' y) by rw [e])
  have H : AlgebraicIndependent ℂ (fun u : Option ι => u.elim (X^d)
      (fun i => expand d hd.ne' (f i))) := by
    convert h.map' inj' using 1
    funext a
    cases a <;> simp [expand_X]
  rw [AlgebraicIndependent.option_iff] at H ⊢
  exact ⟨H.1,fun e => H.2 (e.pow _)⟩

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C]
    [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [Algebra K ℂ]
abbrev lab (q : ℕ) := {m : ℕ // 0 < m ∧ Nat.Coprime m q}
def scalar (f : Germ K) := PowerSeries.map (algebraMap K ℂ) (II105.hassePair 0 0 f)
theorem terminal (t : Data l q I G) (j : K →+* L) (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K) (hq : 2 ≤ q) (c : Nat.Coprime q l)
    (test : II106.tests C t)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (b : Block N) (g : G b.1) (H : ℕ) :
    AlgebraicIndependent base (fun n : lab q => atN (scalar (F b g)) (q^H*n.val)) := by
  obtain ⟨w⟩ := II155.setup C hq
  have ct := II204.cor204 t j N F hq c test w nodes sol
  let z : lab q → Index q G N := fun n => ⟨⟨b,g,n.val,0,0,0⟩,n.property⟩
  have zi : Function.Injective z := fun _ _ e => Subtype.ext (congrArg
    (fun a : Index q G N => a.val.2.2.1) e)
  have A := extendAI _ (joint N F ct (z ⟨1,by simp⟩))
  have D : AlgebraicIndependent ℂ (fun u : Option (lab q) =>
      u.elim X (fun n => PowerSeries.map (algebraMap K ℂ) (series F (z n)))) := by
    convert A.comp (Option.map z) (Option.map_injective zi) using 1
    funext a
    cases a <;> simp
  have pos := pow_pos (by omega : 0 < q) H
  convert dilateAI _ D _ pos using 1
  funext n
  rw [atN,dite_eq_left (Nat.mul_pos pos n.property.1)]
  change _ = inc (expand _ _ (PowerSeries.map _ (expand n.val n.property.1.ne'
    (II105.hassePair 0 0 (F b g)))))
  rw [PowerSeries.map_expand,← expand_mul]
  rfl
end II266
