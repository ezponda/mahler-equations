import Plane
import Denominator
import TwoBases

/-!
# Article I, 8.3, from denominator support to the local bound

This module uses the actual finite union of the denominator supports
in the presentations. No two primitive rays or coprimality hypotheses
are needed from the caller. A separate input is the presentation of
each function over the chosen denominators.
-/

set_option autoImplicit false
open ArticleI I4Contacto I4Contacto.Angles Finset
open scoped Classical

namespace BetaI.Bridge
noncomputable section

variable {S : Alphabet}

def vec (a : Expn S) : S → ℚ := fun i => (a i : ℚ)

def weight (S : Alphabet) : (S → ℚ) →ₗ[ℚ] ℚ :=
  { toFun := fun x => ∑ i, x i
    map_add' := by intros; simp [sum_add_distrib]
    map_smul' := by intros; simp [mul_sum] }

def unitVec (a : Expn S) : S → ℚ := (weight S (vec a))⁻¹ • vec a

lemma wt_pos (a : Expn S) (h : a ≠ 0) : 0 < weight S (vec a) := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hh
    exact h (by ext j; simp [hh j])
  change 0 < ∑ j : S, (a j : ℚ)
  apply sum_pos' (fun j _ => Nat.cast_nonneg _)
  exact ⟨i,mem_univ _,by exact_mod_cast Nat.pos_of_ne_zero hi⟩

lemma idx_lt (hs : PrimeSet S) (a : Expn S) (h : a ≠ 0) : 1 < index S a := by
  have hn : index S a ≠ 1 := by
    intro he
    exact h (indexInj hs (he.trans (show 1 = index S 0 by simp [index])))
  have := indexPos hs a
  omega

lemma scale (m : ℕ) (a : Expn S) : index S (m • a) = (index S a)^m := by
  induction m with
  | zero => simp [index]
  | succ n ih => rw [succ_nsmul, indexAdd, ih, pow_succ]

lemma ratio {c : ℚ} (hc : 0 ≤ c) :
    ∃ r n : ℕ, n ≠ 0 ∧ c = (r : ℚ) / n := by
  refine ⟨c.num.toNat,c.den,c.den_ne_zero,?_⟩
  have h : 0 ≤ c.num := Rat.num_nonneg.mpr hc
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h, Rat.num_div_den]

lemma ray_of_segment (a b x : Expn S) (ha : a ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0)
    (h : unitVec x ∈ segment ℚ (unitVec a) (unitVec b)) :
    Denominator.Ray (index S a) (index S b) (index S x) := by
  obtain ⟨c,d,hc,hd,_,eq⟩ := h
  have h1 := wt_pos a ha
  have h2 := wt_pos b hb
  have h3 := wt_pos x hx
  have e : vec x = (weight S (vec x) * (c * (weight S (vec a))⁻¹)) • vec a +
      (weight S (vec x) * (d * (weight S (vec b))⁻¹)) • vec b := by
    simp only [unitVec, smul_smul] at eq
    simpa only [smul_add, smul_smul, mul_inv_cancel₀ h3.ne', one_smul] using
      (congrArg (fun v => weight S (vec x) • v) eq).symm
  obtain ⟨r,n,hn,ec⟩ := ratio (show 0 ≤ weight S (vec x) * (c * (weight S (vec a))⁻¹) by positivity)
  obtain ⟨s,m,hm,ed⟩ := ratio (show 0 ≤ weight S (vec x) * (d * (weight S (vec b))⁻¹) by positivity)
  rw [ec,ed] at e
  have h' : (n*m) • x = (r*m) • a + (s*n) • b := by
    ext i
    simp only [Finsupp.nsmul_apply, Finsupp.add_apply, smul_eq_mul]
    have ei := congrFun e i
    simp only [vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ei
    apply (Nat.cast_inj (R := ℚ)).mp
    push_cast
    rw [ei]
    field_simp
  exact ⟨n*m,r*m,s*n,mul_ne_zero hn hm,by rw [← scale,h',indexAdd,scale,scale]⟩

def dim (t : Finset (Expn S)) :=
  Module.finrank ℚ (Submodule.span ℚ (vec '' (t : Set (Expn S))))

theorem twoRays (hs : PrimeSet S) (t : Finset (Expn S)) (hd : dim t ≤ 2) :
    ∃ p q : ℕ, 1 < p ∧ 1 < q ∧ ∀ x ∈ t, Denominator.Ray p q (index S x) := by
  let u := t.erase 0
  by_cases hu : u.Nonempty
  · let w := u.image unitVec
    have le : Submodule.span ℚ (w : Set (S → ℚ)) ≤
        Submodule.span ℚ (vec '' (t : Set (Expn S))) := by
      apply Submodule.span_le.mpr
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (show v ∈ u.image unitVec from hv)
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (show vec x ∈ vec '' (t : Set (Expn S)) from ⟨x,(mem_erase.mp hx).2,rfl⟩))
    have hn : ∀ v ∈ w, weight S v = 1 := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      have h := wt_pos x (mem_erase.mp hx).1
      rw [unitVec, map_smul, smul_eq_mul, inv_mul_cancel₀ h.ne']
    obtain ⟨v,hv,z,hz,hseg⟩ := Plane.exists_segment w (hu.image _) (weight S) hn
      ((Submodule.finrank_mono le).trans hd)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
    have a0 := (mem_erase.mp ha).1
    have b0 := (mem_erase.mp hb).1
    refine ⟨_,_,idx_lt hs a a0,idx_lt hs b b0,?_⟩
    intro x hx
    by_cases h : x = 0
    · rw [h, show index S 0 = 1 by simp [index]]
      exact Denominator.Ray.one _ _
    exact ray_of_segment a b x a0 b0 h (hseg _ (mem_image_of_mem unitVec (mem_erase.mpr ⟨h,hx⟩)))
  · refine ⟨2,2,by decide,by decide,?_⟩
    intro x hx
    have : x = 0 := by
      by_contra h
      exact hu ⟨x,mem_erase.mpr ⟨h,hx⟩⟩
    rw [this, show index S 0 = 1 by simp [index]]
    exact Denominator.Ray.one _ _

/-- Two directions for a finite set of normal-form denominators. -/
theorem localOfPlane {E I : Type} [Field E] [NumberField E] [Fintype I]
    {f : I → Series} {α : K} (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (a : ∀ i, Effective.Data S (f i))
    (hd : dim (univ.biUnion fun i => (a i).Q.support) ≤ 2) :
    FaceLocalBound φ f α := by
  obtain ⟨p,q,hp,hq,h⟩ := twoRays hs _ hd
  obtain ⟨C,hC,hcone⟩ := Denominator.supportOfDenominator a
    (fun i b hb => h b (mem_biUnion.mpr ⟨i,mem_univ i,hb⟩))
  exact TwoBases.coneLocalAtPlace hs sol v φ nz lt hp hq hC a hcone

end
end BetaI.Bridge
