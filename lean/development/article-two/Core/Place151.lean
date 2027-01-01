import Core.Skeleton150
noncomputable section
namespace II151
open Polynomial II119
variable (p : ℕ) [hp : Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [IsAlgClosure ℚ_[p] L]
include p in
theorem na (x y : L) : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := by
  simp only [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]]
  exact isNonarchimedean_spectralNorm x y
def ball (p : ℕ) [Fact p.Prime] (L : Type) [NormedField L] [NormedAlgebra ℚ_[p] L] [IsAlgClosure ℚ_[p] L] :
    Subring L where
  carrier := {x | ‖x‖ ≤ 1}
  add_mem' {x y} h g := (na p L x y).trans (max_le h g)
  zero_mem' := by simp
  neg_mem' {x} h := by simpa using h
  one_mem' := by simp
  mul_mem' {x y} h g := by
    change ‖x*y‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right h (norm_nonneg y)).trans ((one_mul _).trans_le g)
def pad : ℤ_[p] →+* ball p L :=
  (inc p L).codRestrict _ (fun x => by
    change ‖algebraMap ℚ_[p] L (x:ℚ_[p])‖ ≤ 1
    rw [norm_algebraMap']
    exact x.property)
theorem nonunit : ¬ IsUnit (p : ball p L) := by
  intro h
  obtain ⟨x,e⟩ := isUnit_iff_exists_inv.mp h
  have z := congrArg (ball p L).subtype e
  rw [map_mul,map_natCast,map_one] at z
  have a : ‖(p:L)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L),norm_algebraMap']
    exact Padic.norm_p_lt_one
  have b := congrArg norm z
  rw [norm_mul,norm_one] at b
  have c := mul_le_mul_of_nonneg_left (show ‖(ball p L).subtype x‖ ≤ 1 from x.property) (norm_nonneg (p:L))
  rw [b,mul_one] at c
  exact a.not_ge c

theorem integralBall (x : ball p L) :
    ∃ P : Polynomial ℤ_[p], P.Monic ∧ P.eval₂ (pad p L) x = 0 := by
  let m := minpoly ℚ_[p] x.val
  have hm : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have h : ‖x.val‖ ≤ 1 := x.property
  rw [NormedAlgebra.norm_eq_spectralNorm ℚ_[p]] at h
  have b := (spectralValue_le_one_iff hm).mp h
  have g : m ∈ lifts (PadicInt.Coe.ringHom (p:=p)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_,b i⟩,rfl⟩
  obtain ⟨P,e⟩ := (mem_lifts _).mp g
  have inj : Function.Injective (PadicInt.Coe.ringHom (p:=p)) := fun a b e => Subtype.ext e
  refine ⟨P,monic_of_injective inj (e.symm ▸ hm),?_⟩
  apply Subtype.ext
  change (ball p L).subtype _ = (ball p L).subtype 0
  rw [map_zero,hom_eval₂]
  change P.eval₂ ((algebraMap ℚ_[p] L).comp PadicInt.Coe.ringHom) x.val = 0
  rw [← eval₂_map,e]
  exact minpoly.aeval _ _

theorem padmod {E : Type} [Field E] [CharP E p] [Algebra (ZMod p) E] (g : ℤ_[p] →+* E) :
    g = (algebraMap (ZMod p) E).comp PadicInt.toZMod := by
  ext x
  let n := (PadicInt.toZMod x).val
  have e : PadicInt.toZMod x = n := (ZMod.natCast_zmod_val _).symm
  have h : x - n ∈ RingHom.ker (PadicInt.toZMod (p:=p)) := by
    rw [RingHom.mem_ker,map_sub,map_natCast,e,sub_self]
  rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at h
  obtain ⟨a,ha⟩ := h
  have r := congrArg g ha
  rw [map_sub,map_natCast,map_mul,map_natCast,CharP.cast_eq_zero E p,zero_mul,sub_eq_zero] at r
  rw [RingHom.comp_apply,e,map_natCast,r]
theorem redExists (C : Type) [Field C] [CharP C p] [Algebra (ZMod p) C] [IsAlgClosed C] :
    Nonempty (ball p L →+* C) := by
  let R := ball p L
  let J : Ideal R := Ideal.span {(p:R)}
  have hJ : J ≠ ⊤ := fun e => nonunit p L (Ideal.span_singleton_eq_top.mp e)
  obtain ⟨M,hm,hM⟩ := Ideal.exists_le_maximal J hJ
  let E := R ⧸ M
  let : Field E := Ideal.Quotient.field M
  let g : R →+* E := Ideal.Quotient.mk M
  let : CharP E p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast g]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hM (Ideal.subset_span (by simp))))
  let : Algebra (ZMod p) E := ZMod.algebra E p
  let : Algebra.IsAlgebraic (ZMod p) E := by
    constructor
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I:=M) x
    obtain ⟨P,m,z⟩ := integralBall p L y
    refine ⟨P.map PadicInt.toZMod,(m.map _).ne_zero,?_⟩
    change eval₂ (algebraMap (ZMod p) E) (g y) _ = 0
    rw [eval₂_map,← padmod p (g.comp (pad p L)),← hom_eval₂,z,map_zero]
  let r : E →ₐ[ZMod p] C := IsAlgClosed.lift
  exact ⟨r.toRingHom.comp g⟩
theorem place (l : ℕ) [Fact l.Prime] (C : Type) [Field C] [CharP C l] [Algebra (ZMod l) C]
    [IsAlgClosed C] {K L : Type} [Field K] [CharZero K] [NormedField L] [NormedAlgebra ℚ_[l] L]
    [IsAlgClosure ℚ_[l] L] (j : K →+* L) :
    ∃ (R : Subring K) (ρ : R →+* C), (∀ x : K, x ∈ R ↔ ‖j x‖ ≤ 1) ∧
    ∃ f : II119.base l j →+* R, R.subtype.comp f = (II119.base l j).subtype ∧
      ρ.comp f = (algebraMap (ZMod l) C).comp (II119.residue l j) := by
  let R := (ball l L).comap j
  let g : R →+* ball l L := (j.comp R.subtype).codRestrict _ (fun x => x.property)
  obtain ⟨r⟩ := redExists l L C
  have eq (x : base l j) : (pad l L (toLocal l j x)).val = j x.val := rep_eq l j x
  let f : base l j →+* R := (base l j).subtype.codRestrict _ (fun x => by
    change j x.val ∈ ball l L
    rw [← eq x]
    exact (pad l L (toLocal l j x)).property)
  refine ⟨R,r.comp g,fun _ => Iff.rfl,f,rfl,?_⟩
  have h : g.comp f = (pad l L).comp (toLocal l j) := by
    apply RingHom.ext
    intro x
    exact Subtype.ext (eq x).symm
  rw [RingHom.comp_assoc,h,← RingHom.comp_assoc,padmod l (r.comp (pad l L))]
  rfl
