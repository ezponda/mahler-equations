import Exact.SectionSpace

/-! Uniform detection on a finite-dimensional space, and the actual
residue sections of shifted dilations. -/
noncomputable section
namespace ArticleI
open PowerSeries Submodule
open scoped Classical
variable {L : Set Series} {p j h r : ℕ} {u : Series}

def silent (W : Submodule K Series) (n : ℕ) : Submodule K Series where
  carrier := {u | u ∈ W ∧ ∀ i < n, coeff i u = 0}
  zero_mem' := ⟨W.zero_mem,by simp⟩
  add_mem' := by
    rintro u v ⟨a,b⟩ ⟨c,d⟩
    exact ⟨W.add_mem a c,fun i hi => by rw [map_add,b i hi,d i hi,add_zero]⟩
  smul_mem' := by
    rintro c u ⟨a,b⟩
    exact ⟨W.smul_mem _ a,fun i hi => by rw [map_smul,b i hi,smul_zero]⟩

theorem finiteDetection (W : Submodule K Series) [FiniteDimensional K W] :
    ∃ B : ℕ, ∀ u ∈ W, u ≠ 0 → ∃ i < B, coeff i u ≠ 0 := by
  let f (n : ℕ) := Module.finrank K (silent W n)
  have ex : ∃ t, ∃ n, f n = t := ⟨_,0,rfl⟩
  obtain ⟨B,e⟩ := Nat.find_spec ex
  refine ⟨B,?_⟩
  intro u mem ne
  by_contra! a
  apply ne
  apply (forall_coeff_eq_zero u).mp
  intro i
  let n := B+i+1
  have le : silent W n ≤ silent W B := fun _ h => ⟨h.1,fun j hj => h.2 j (by unfold n;omega)⟩
  have sub : silent W B ≤ W := fun _ h => h.1
  let : FiniteDimensional K (silent W B) := Module.Finite.of_injective
    (Submodule.inclusion sub) (Submodule.inclusion_injective sub)
  have eq := Submodule.eq_of_le_of_finrank_le le
    (show f B ≤ f n by rw [e];exact Nat.find_min' ex ⟨n,rfl⟩)
  have t : u ∈ silent W n := eq.symm ▸ (show u ∈ silent W B from ⟨mem,a⟩)
  exact t.2 i (by unfold n;omega)

theorem shiftFinite (h : ℕ) (l : L.Finite) : FiniteDimensional K (shifts h L) := by
  apply FiniteDimensional.span_of_finite
  apply ((Set.finite_Iic h).image2 (fun (j : ℕ) (u : Series) => X^j*u) l).subset
  rintro _ ⟨j,hj,u,hu,rfl⟩
  exact ⟨j,hj,u,hu,rfl⟩

def residueSection (p r : ℕ) : Module.End K Series where
  toFun f := mk fun i => coeff (p*i+r) f
  map_add' f g := by ext; simp
  map_smul' c f := by ext; simp

theorem residueCoeff (p r i : ℕ) (u : Series) :
    coeff i (residueSection p r u) = coeff (p*i+r) u := by simp [residueSection]

theorem residueShift (hp : 0 < p) (hr : r < p) (j : ℕ) (u : Series) :
    residueSection p r (X^j * V p u) =
      if j%p = r then X^(j/p)*u else 0 := by
  ext i
  rw [residueCoeff,coeff_X_pow_mul',V,coeff_mk]
  by_cases e : j%p = r
  · rw [if_pos e,coeff_X_pow_mul']
    have dec : p*(j/p)+r = j := by rw [← e,Nat.div_add_mod]
    by_cases v : j/p ≤ i
    · have le := Nat.mul_le_mul_left p v
      have z : p*i+r-j = p*(i-j/p) := by rw [Nat.mul_sub];omega
      rw [if_pos v,if_pos (show j ≤ p*i+r by omega),z,if_pos (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ hp]
    · have lt := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge v) hp
      rw [if_neg v,if_neg (show ¬j ≤ p*i+r by omega)]
  rw [if_neg e,map_zero]
  split
  next t =>
    rw [if_neg]
    rintro ⟨k,hk⟩
    have z : p*i+r = j+p*k := by omega
    apply e
    simpa [Nat.add_mod,Nat.mod_eq_of_lt hr] using (congrArg (· % p) z).symm
  rfl

theorem sectionShifts (hp : 0 < p) (hr : r < p) (hu : u ∈ shifts h (V p '' L)) :
    residueSection p r u ∈ shifts (h/p) L := by
  induction hu using span_induction with
  | mem v hv =>
    obtain ⟨j,hj,_,⟨t,ht,rfl⟩,rfl⟩ := hv
    rw [residueShift hp hr]
    split
    · exact shiftMem ht (Nat.div_le_div_right hj)
    exact zero_mem _
  | zero => simp
  | add x y _ _ a b => rw [map_add];exact add_mem a b
  | smul a x _ e => rw [map_smul];exact smul_mem _ a e

theorem someSection (hp : 0 < p) (ne : u ≠ 0) :
    ∃ r < p, residueSection p r u ≠ 0 := by
  by_contra! h
  apply ne
  apply (forall_coeff_eq_zero u).mp
  intro i
  have t := congrArg (coeff (i/p)) (h (i%p) (Nat.mod_lt i hp))
  rwa [residueCoeff,Nat.div_add_mod,map_zero] at t
end ArticleI
