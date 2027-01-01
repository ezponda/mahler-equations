import Core.ThreeSeries174
import Mathlib.FieldTheory.RatFunc.AsPolynomial
noncomputable section
namespace II174
open II106 II150 II155 IntermediateField
variable {C : Type} [Field C] {q : ℕ} (w : Setup C q) (m : ℕ) (hm : 0 < m)
def Curve (C : Type) [Field C] (q : ℕ) : Prop :=
  ∀ (x y : O C), Transcendental C x → Algebra.IsAlgebraic C⟮x⟯ (O C) →
   ∀ σ : O C ≃ₐ[C] O C, σ x = x^q → y ∈ IntermediateField.adjoin C {x, σ y} →
   ∃ (e : ℕ) (ξ : C) (t : O C), 0<e ∧ Nat.Coprime e q ∧ t^e=x ∧
     σ t = algebraMap C (O C) ξ*t^q ∧ IntermediateField.adjoin C {x,y} = C⟮t⟯

theorem rat_mem {F : Type} [Field F] [Algebra F (O C)] (T : IntermediateField F (O C))
    (ι : RatFunc C →+* O C) (hc : ∀ c, ι (RatFunc.C c) ∈ T) (hx : ι RatFunc.X ∈ T)
    (r : RatFunc C) : ι r ∈ T := by
  have P (p : Polynomial C) : ι (algebraMap (Polynomial C) (RatFunc C) p) ∈ T := by
    induction p using Polynomial.induction_on' with
    | add p q a b => rw [map_add,map_add]; exact T.add_mem a b
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
        RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      exact T.mul_mem (hc c) (pow_mem hx n)
  rw [← RatFunc.num_div_denom r,map_div₀]
  exact T.div_mem (P _) (P _)

theorem mainAlgebraic (hm : 0 < m) :
    Algebra.IsAlgebraic C⟮w.world.x^m⟯ (O C) := by
  let D := C⟮w.world.x^m⟯
  have h : IsIntegral D w.world.x :=
    IsIntegral.of_pow hm (isIntegral_algebraMap (R:=D) (x:=⟨_,mem_adjoin_simple_self C _⟩))
  let T := IntermediateField.adjoin D ({w.world.x} : Set (O C))
  have alg : Algebra.IsAlgebraic D T := isAlgebraic_adjoin_simple h
  have hc (c : C) : II155.i C (RatFunc.C c) ∈ T :=
    T.algebraMap_mem ⟨_,D.algebraMap_mem c⟩
  let ι := (II155.i C).codRestrict T (rat_mem T _ hc (mem_adjoin_simple_self _ w.world.x))
  constructor
  intro z
  refine IsAlgebraic.restrictScalars D (S:=T) ?_
  obtain ⟨P,hP,e⟩ := Algebra.IsAlgebraic.isAlgebraic (R:=RatFunc C) z
  refine ⟨P.map ι,Polynomial.map_ne_zero hP,?_⟩
  rw [Polynomial.aeval_def,Polynomial.eval₂_map]
  exact e

private theorem adj (f y : O C) :
    (letI := (rho w m hm).toAlgebra
     y ∈ IntermediateField.adjoin (RatFunc C) ({f} : Set (O C))) ↔
      y ∈ IntermediateField.adjoin C {w.world.x^m,f} := by
  let := (rho w m hm).toAlgebra
  let T := IntermediateField.adjoin C ({w.world.x^m,f} : Set (O C))
  let D := IntermediateField.adjoin (RatFunc C) ({f} : Set (O C))
  constructor
  · intro h
    change y ∈ T
    induction h using IntermediateField.adjoin_induction with
    | mem a ha => exact IntermediateField.subset_adjoin _ _ (by simp [Set.mem_singleton_iff.mp ha])
    | algebraMap r =>
      apply rat_mem T (rho w m hm) _ _ r
      · intro c; rw [rho_C]; exact T.algebraMap_mem c
      · rw [rho_X]; exact IntermediateField.subset_adjoin _ _ (by simp)
    | add _ _ _ _ h g => exact T.add_mem h g
    | mul _ _ _ _ h g => exact T.mul_mem h g
    | inv _ _ h => exact T.inv_mem h
  · intro h
    change y ∈ D
    induction h using IntermediateField.adjoin_induction with
    | mem a ha =>
      rcases Set.mem_insert_iff.mp ha with rfl|ha
      · rw [← rho_X w m hm]
        exact D.algebraMap_mem _
      · exact IntermediateField.subset_adjoin _ _ ha
    | algebraMap c =>
      change w.world.c c ∈ D
      rw [← rho_C w m hm]
      exact D.algebraMap_mem _
    | add _ _ _ _ h g => exact D.add_mem h g
    | mul _ _ _ _ h g => exact D.mul_mem h g
    | inv _ _ h => exact D.inv_mem h

theorem stableOfCurve (curve : Curve C q) : StableTwo w m hm := by
  intro f h
  have tx : Transcendental C w.world.x := by
    rintro ⟨P,hP,e⟩
    exact hP (w.world.transcendental P e)
  let σ : O C ≃ₐ[C] O C := { w.σ with commutes' := fun c => w.world.fix c }
  have move : σ (w.world.x^m) = (w.world.x^m)^q := by
    rw [map_pow,show σ w.world.x = w.world.x^q from w.world.move,pow_right_comm]
  obtain ⟨e,ξ,t,he,cop,pow,act,eq⟩ :=
    curve _ f (tx.pow hm) (mainAlgebraic w m hm) σ move ((adj w m hm (w.σ f) f).mp h)
  have ht : Transcendental C t := by
    intro ht
    exact tx.pow hm (pow ▸ ht.pow e)
  let τ := RatFunc.algEquivOfTranscendental t ht
  let ρ := C⟮t⟯.val.comp τ.toAlgHom
  have hx : ρ RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t ht
  refine ⟨e,ξ,ρ.toRingHom,he,cop,fun c => ρ.commutes c,?_,?_,?_,?_⟩
  · change (ρ RatFunc.X)^e = _
    rw [hx,pow]
  · change σ (ρ RatFunc.X) = _ * (ρ RatFunc.X)^q
    rw [hx]
    exact act
  · have hf : f ∈ C⟮t⟯ := by
      rw [← eq]
      exact IntermediateField.subset_adjoin _ _ (by simp)
    exact ⟨τ.symm ⟨f,hf⟩,congrArg Subtype.val (τ.apply_symm_apply ⟨f,hf⟩)⟩
  · apply (adj w m hm _ _).mpr
    change ρ RatFunc.X ∈ _
    rw [hx,eq]
    exact mem_adjoin_simple_self _ _
end II174
