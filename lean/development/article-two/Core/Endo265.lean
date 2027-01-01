import Core.Orbit264
noncomputable section
namespace II265
open II185 PowerSeries
variable {b : ℕ}
theorem inj (hb : 0 < b) : Function.Injective (inc.comp (expand b hb.ne').toRingHom) := by
  intro x y h
  have e : expand b hb.ne' x = expand b hb.ne' y := IsFractionRing.injective (PowerSeries ℂ) Fr h
  ext n
  exact (coeff_expand_mul b hb.ne' x n).symm.trans
    ((congrArg (coeff (b*n)) e).trans (coeff_expand_mul b hb.ne' y n))
def act (hb : 0 < b) : Fr →+* Fr := IsFractionRing.lift (inj hb)
theorem act_inc (hb : 0 < b) (f : PowerSeries ℂ) :
    act hb (inc f) = inc (expand b hb.ne' f) :=
  IsFractionRing.lift_algebraMap (inj hb) f
theorem stable (hb : 0 < b) (z : base) :
    act hb (algebraMap base Fr z) ∈ Set.range (algebraMap base Fr) := by
  suffices act hb z.val ∈ base from ⟨⟨_,this⟩,rfl⟩
  obtain ⟨x,hx⟩ := z
  change act hb x ∈ base
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    obtain rfl := Set.mem_singleton_iff.mp ht
    rw [act_inc,expand_X,map_pow]
    exact base.pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) b
  | algebraMap a =>
    rw [IsScalarTower.algebraMap_apply ℂ (PowerSeries ℂ) Fr]
    change act hb (inc (C a)) ∈ base
    rw [act_inc,expand_C]
    exact base.algebraMap_mem a
  | add x y _ _ h g => rw [map_add]; exact base.add_mem h g
  | mul x y _ _ h g => rw [map_mul]; exact base.mul_mem h g
  | inv x _ h => rw [map_inv₀]; exact base.inv_mem h
def atN (f : PowerSeries ℂ) (n : ℕ) := if h : 0 < n then inc (expand n h.ne' f) else 0
theorem step (hb : 0 < b) (f : PowerSeries ℂ) (n : ℕ) :
    act hb (atN f (b^n)) = atN f (b^(n+1)) := by
  simp only [atN,dite_eq_left (pow_pos hb _),act_inc,← expand_mul]
  congr 3
  exact (pow_succ' b n).symm
theorem orbit (hb : 0 < b) (f : PowerSeries ℂ) (u : ℕ → ℕ)
    (h : AlgebraicIndependent base (fun n => atN f (b^(u n)))) :
    AlgebraicIndependent base (fun n : ℕ => atN f (b^n)) :=
  II264.orbit _ _ (stable hb) (step hb f) u h
end II265
