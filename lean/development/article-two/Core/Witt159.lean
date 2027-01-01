import Core.Return159

noncomputable section
namespace II159
open II150
attribute [local instance] II118.psZero
variable (l : ℕ) [hp : Fact l.Prime] {K L : Type} [Field K] [CharZero K]
  [NormedField L] [NormedAlgebra ℚ_[l] L] (j : K →+* L)
  (C : Type) [Field C] [Algebra (ZMod l) C]

def redLift : PowerSeries (II119.base l j) →+* WittVector l (PowerSeries C) :=
  (WittVector.map (PowerSeries.map ((algebraMap (ZMod l) C).comp (II119.residue l j)))).comp
    (II118.lift l (II118.expandRing _ l hp.out.ne_zero)
      (II118.seriesLift l (II119.residue l j) (fun u => (II119.ker l j u).mp) ZMod.pow_card))

theorem redShift (F : PowerSeries (II119.base l j)) :
    redLift l j C (PowerSeries.expand l hp.out.ne_zero F) =
      WittVector.frobenius (redLift l j C F) := by
  simp only [redLift,RingHom.comp_apply]
  rw [← II118.frobCompat]
  have e := II118.shift l (II118.expandRing _ l hp.out.ne_zero)
    (II118.seriesLift l (II119.residue l j) (fun u => (II119.ker l j u).mp) ZMod.pow_card) F
  rw [← e]
  rfl

theorem redExpand (q : ℕ) (hq : q ≠ 0) (F : PowerSeries (II119.base l j)) :
    redLift l j C (PowerSeries.expand q hq F) =
      WittVector.map (II118.expandRing C q hq) (redLift l j C F) := by
  simp only [redLift,RingHom.comp_apply]
  have e := II118.commutes l (II119.residue l j) (fun u => (II119.ker l j u).mp)
    ZMod.pow_card F q hq
  dsimp only at e
  rw [e]
  ext n
  simp only [WittVector.map_coeff,II118.expandRing,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  rw [PowerSeries.map_expand]

variable {l j} {I : Type} {G : I → Type}
theorem redVec (s : Columns l j G) (q : ℕ) (hq : q ≠ 0) (i : Fin s.count)
    (n : ℕ) (hn : n < s.len i) :
    (vec s (fun k => PowerSeries.expand q hq (reduced C s k)) i).coeff n =
    (redLift l j C (PowerSeries.expand q hq (argument s i))).coeff n := by
  rw [redExpand]
  simp only [vec,WittVector.coeff_mk,dite_eq_left hn,reduced,lifted,Equiv.apply_symm_apply,
    redLift,RingHom.comp_apply,WittVector.map_coeff]
  have e : (s.index (s.index.symm ⟨i,⟨n,hn⟩⟩)).2.val = n :=
    congrArg (fun z : Σ i, Fin (s.len i) => z.2.val) (s.index.apply_symm_apply ⟨i,⟨n,hn⟩⟩)
  rw [e]
  rfl

end II159
