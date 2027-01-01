import CandidateII.Mixed.Main56
import Mathlib.NumberTheory.Padics.Complex

/-!
# The constant equations alone, without auxiliary data

First assertion of Lemma `mixed:transport` and first sentence of Theorem `mixed:weights` (ii), over an
algebraic closure `K` of `ℚ`, at an infinite place and at a finite place, with the auxiliary fields and
the embedding of `K` supplied (`ℚ̄_ℓ`, `𝔽̄_ℓ`) and with no variable equation. In particular the
hypotheses of the general statements are satisfiable. `constants_padic` takes the values in `ℂ_p`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II106

/-- The empty system of variable equations. -/
def emptyData (l q : ℕ) : Data l q Empty (fun _ => Unit) where
  A := Empty.elim
  B := Empty.elim
  D := Empty.elim
  more := Empty.elim
  P := fun i => i.elim
  p := fun i => i.elim
  a := fun i => i.elim
  b := fun i => i.elim
  ok := fun i => i.elim

theorem emptyData_tests (l q : ℕ) (C : Type) [Field C] : tests C (emptyData l q) :=
  ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩

variable {l q : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [IsAlgClosed K] {r : ℕ} (Es : Fin r → ConstEq l q) (hq : 2 ≤ q) (hql : Nat.Coprime q l) (α : K)

omit [IsAlgClosed K] in
/-- An embedding of `K` in `ℚ̄_ℓ`. -/
theorem exists_embedding (l : ℕ) [Fact l.Prime] : Nonempty (K →+* PadicAlgCl l) :=
  ⟨(IsAlgClosed.lift (R := ℚ) (S := K) (M := PadicAlgCl l)).toRingHom⟩

include hq hql in
/-- **Constant equations at an infinite place**: the divided differences with any symbols, and the
solutions themselves for distinct symbols. -/
theorem constants_complex [Algebra K ℂ] (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1) :
    AlgebraicIndependent K (chainValue ℂ q (chainSymbols Es) α 0 : ChainIndex q r → ℂ) ∧
      (Function.Injective (fun i => (Es i).symbol) →
        AlgebraicIndependent K (fun x : Fin r × Label q => wValue ℂ Es α x.1 x.2.val)) := by
  obtain ⟨j⟩ := exists_embedding (K := K) l
  have T := emptyData_tests l q (AlgebraicClosure (ZMod l))
  exact ⟨transport_constants (emptyData l q) ℂ j
      (transport_complex (C := AlgebraicClosure (ZMod l)) (emptyData l q) j) α hq hql T ha hz r Es,
    fun h => ((mixed_weights_complex (C := AlgebraicClosure (ZMod l)) (emptyData l q) (fun _ => ∅) j α
      hq hql T ha hz (fun i => i.elim) (fun b => b.1.elim) (fun b => b.1.elim) r Es).2 h).1⟩

include hq hql in
/-- **Constant equations at a finite place**, with values in a complete ultrametric field over `ℚ_p`. -/
theorem constants_finite {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω] (p : ℕ)
    [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω] [IsUltrametricDist Ω]
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1) :
    AlgebraicIndependent K (chainValue Ω q (chainSymbols Es) α 0 : ChainIndex q r → Ω) ∧
      (Function.Injective (fun i => (Es i).symbol) →
        AlgebraicIndependent K (fun x : Fin r × Label q => wValue Ω Es α x.1 x.2.val)) := by
  obtain ⟨j⟩ := exists_embedding (K := K) l
  have T := emptyData_tests l q (AlgebraicClosure (ZMod l))
  exact ⟨transport_constants (emptyData l q) Ω j
      (transport_finite (p := p) (C := AlgebraicClosure (ZMod l)) (emptyData l q) j) α hq hql T ha hz r Es,
    fun h => ((mixed_weights_finite (p := p) (C := AlgebraicClosure (ZMod l)) (emptyData l q) (fun _ => ∅)
      j α hq hql T ha hz (fun i => i.elim) (fun b => b.1.elim) (fun b => b.1.elim) r Es).2 h).1⟩

include hq hql in
/-- The finite case with values in `ℂ_p`. -/
theorem constants_padic (p : ℕ) [Fact p.Prime] [Algebra K ℂ_[p]]
    (ha : 0 < ‖algebraMap K ℂ_[p] α‖) (hz : ‖algebraMap K ℂ_[p] α‖ < 1)
    (h : Function.Injective (fun i => (Es i).symbol)) :
    AlgebraicIndependent K (fun x : Fin r × Label q => wValue ℂ_[p] Es α x.1 x.2.val) :=
  (constants_finite Es hq hql α p ha hz).2 h

end CandidateII.Mixed
