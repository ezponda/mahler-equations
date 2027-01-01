import Exact.RegularExtractor
import Exact.Expansion
import Exact.SeedRational

/-! Rational seeds at one fixed conductor. The kernel equations on
unit fibres have an integral basis over the actual field K. -/
noncomputable section
namespace ArticleI
open DirichletCharacter Finset Submodule
open scoped Classical
variable {M : ℕ} [NeZero M]

def fibreSpace (M : ℕ) [NeZero M] : Submodule K ((ZMod M)ˣ → K) where
  carrier := {g | ∀ d : ℕ, ∀ h : d ∣ M, d < M → ∀ i : (ZMod d)ˣ,
    ∑ j : (ZMod M)ˣ with ZMod.unitsMap h j = i, g j = 0}
  zero_mem' := by intro d h _ i;simp
  add_mem' := by
    intro x y a b d h lt i
    simp [sum_add_distrib,a d h lt i,b d h lt i]
  smul_mem' := by
    intro c x a d h lt i
    simp [← mul_sum,a d h lt i]

def primitiveColumns (M : ℕ) :=
  {g : (ZMod M)ˣ → K | ∃ χ : DirichletCharacter K M, χ.IsPrimitive ∧ g = fun u : (ZMod M)ˣ => χ u}

theorem primitiveFibreSpace :
    span K (primitiveColumns M) = fibreSpace M := by
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨χ,hχ,rfl⟩ d hd lt i
    have e : (χ⁻¹).conductor = M := by
      rw [conductor_inv,(isPrimitive_def _).mp hχ]
    apply embed.injective
    rw [map_sum,map_zero]
    simpa only [dualWeight,MulChar.inv_apply_eq_inv',map_inv₀,inv_inv] using
      characterFibre χ⁻¹ hd (lt.trans_eq e.symm) i
  intro g hg
  let : NeZero (Monoid.exponent (ZMod M)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let := enoughK (Monoid.exponent (ZMod M)ˣ)
  let c := fun χ : DirichletCharacter K M => ∑ i : (ZMod M)ˣ, g i * χ (i.val⁻¹)
  have ht : (M.totient : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  have id : g = (M.totient:K)⁻¹ • ∑ χ, c χ • (fun j : (ZMod M)ˣ => χ j) := by
    funext j
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,c,Finset.sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum]
    simp_rw [fun i : (ZMod M)ˣ => sum_char_inv_mul_char_eq K i.isUnit j.val]
    simp [Units.val_inj,mul_ite,ht,mul_comm]
  rw [id]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro χ _
  by_cases pr : χ.IsPrimitive
  · exact Submodule.smul_mem _ _ (subset_span ⟨χ,pr,rfl⟩)
  have hd := χ.conductor_dvd_level
  have lt := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos _) hd) pr
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have vanish : c χ = 0 := by
    unfold c
    rw [← sum_fiberwise_of_maps_to (g:=ZMod.unitsMap hd) (fun _ _ => mem_univ _)]
    apply sum_eq_zero
    intro a _
    have z := hg _ hd lt a
    refine Eq.trans ?_ (show (∑ i with ZMod.unitsMap hd i = a, g i) *
        χ.primitiveCharacter (a.val⁻¹) = 0 by rw [z,zero_mul])
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have t := (mem_filter.mp hi).2
    rw [← t,ZMod.inv_coe_unit,ZMod.inv_coe_unit,← map_inv,
      ZMod.unitsMap_val,← changeLevel_eq_cast_of_dvd _ hd,χ.changeLevel_primitiveCharacter]
  rw [vanish,zero_smul]
  exact zero_mem _

def integralColumns (M : ℕ) [NeZero M] :=
  {v : (ZMod M)ˣ → K | v ∈ fibreSpace M ∧ ∀ u, ∃ z : ℤ, v u = z}

theorem rationalFibre {v : (ZMod M)ˣ → ℚ}
    (hv : (fun i => algebraMap ℚ K (v i)) ∈ fibreSpace M) :
    (fun i => algebraMap ℚ K (v i)) ∈ span K (integralColumns M) := by
  let m := ∏ i, (v i).den
  have pm : 0 < m := prod_pos fun i _ => (v i).den_pos
  have nz : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr pm.ne'
  rw [← inv_smul_smul₀ nz (fun i => algebraMap ℚ K (v i))]
  apply Submodule.smul_mem
  apply subset_span
  refine ⟨(fibreSpace M).smul_mem _ hv,fun i => ?_⟩
  obtain ⟨d,e⟩ : (v i).den ∣ m := dvd_prod_of_mem _ (mem_univ i)
  refine ⟨d * (v i).num,?_⟩
  have t := congrArg (algebraMap ℚ K) (v i).den_mul_eq_num
  rw [map_mul,map_natCast,map_intCast] at t
  simp only [Pi.smul_apply,smul_eq_mul,e,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,← t]
  ring

theorem integralSpans :
    span K (integralColumns M) = fibreSpace M := by
  refine le_antisymm (span_le.mpr fun _ h => h.1) ?_
  intro g hg
  let B := Module.Free.chooseBasis ℚ K
  let t := univ.biUnion fun i => (B.repr (g i)).support
  let v := fun j i => algebraMap ℚ K (B.coord j (g i))
  have mem (j) : v j ∈ fibreSpace M := by
    intro d h lt i
    unfold v
    rw [← map_sum,← map_sum,hg d h lt i,map_zero,map_zero]
  have e : g = ∑ j ∈ t, B j • v j := by
    funext i
    rw [Finset.sum_apply]
    have h : (B.repr (g i)).support ⊆ t :=
      subset_biUnion_of_mem (fun j => (B.repr (g j)).support) (mem_univ i)
    have rep : ∑ j ∈ (B.repr (g i)).support, (B.repr (g i)) j • B j = g i := by
      simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using B.linearCombination_repr (g i)
    refine rep.symm.trans ?_
    refine (sum_subset h (f:=fun j => (B.repr (g i)) j • B j)
      (fun j _ n => by rw [Finsupp.notMem_support_iff.mp n,zero_smul])).trans ?_
    apply sum_congr rfl
    intro j _
    simp [v,Algebra.smul_def,mul_comm]
  rw [e]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (rationalFibre (mem j)))

theorem integralBasis (M : ℕ) [NeZero M] :
    ∃ (I : Type) (_ : Fintype I) (v : I → (ZMod M)ˣ → K),
      LinearIndependent K v ∧ (∀ i, v i ∈ integralColumns M) ∧
        span K (Set.range v) = span K (primitiveColumns M) := by
  obtain ⟨I,b,_,e,h⟩ := exists_linearIndependent' K (Subtype.val : integralColumns M → _)
  let := h.finite
  refine ⟨I,Fintype.ofFinite I,_,h,fun i => (b i).property,?_⟩
  rw [e,Subtype.range_coe,integralSpans,primitiveFibreSpace]

open PowerSeries

def zeroExtension (v : (ZMod M)ˣ → K) (a : ZMod M) :=
  if h : IsUnit a then v h.unit else 0

def periodicSeed (M k : ℕ) [NeZero M] : ((ZMod M)ˣ → K) →ₗ[K] Series where
  toFun v := mk fun n => if n = 0 then 0 else (n:K)^k*zeroExtension v (n : ZMod M)
  map_add' v w := by
    ext n
    simp only [map_add,coeff_mk,zeroExtension]
    split_ifs <;> simp [mul_add]
  map_smul' c v := by
    ext n
    simp only [RingHom.id_apply,map_smul,coeff_mk,zeroExtension]
    split_ifs <;> simp [mul_left_comm]

theorem periodicCoeff (v : (ZMod M)ˣ → K) (k n : ℕ) :
    coeff n (periodicSeed M k v) = if n = 0 then 0 else (n:K)^k*zeroExtension v (n : ZMod M) :=
  by simp [periodicSeed]

theorem periodicInj (k : ℕ) : Function.Injective (periodicSeed M k) := by
  intro v w e
  funext i
  let n := i.val.val+M
  have pos : 0 < n := Nat.add_pos_right _ (NeZero.pos M)
  have id : (n : ZMod M) = i.val := by simp [n]
  have g := congrArg (coeff n) e
  rw [periodicCoeff,periodicCoeff,if_neg pos.ne',if_neg pos.ne',id] at g
  simpa [zeroExtension,i.isUnit] using
    mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr pos.ne' : (n:K) ≠ 0)) g

theorem periodicCharacter (χ : DirichletCharacter K M) (k : ℕ) :
    periodicSeed M k (fun i => χ i.val) = weighted χ k := by
  ext n
  rw [periodicCoeff,weighted,coeff_mk]
  by_cases h : IsUnit (n : ZMod M)
  · simp [zeroExtension,h]
  simp [zeroExtension,h,MulChar.map_nonunit χ h]

theorem integralSeedBasis (M : ℕ) [NeZero M] :
    ∃ (I : Type) (_ : Fintype I) (v : I → (ZMod M)ˣ → K),
      (∀ i, v i ∈ integralColumns M) ∧ ∀ k : ℕ,
      LinearIndependent K (periodicSeed M k ∘ v) ∧
      (∀ i, AllowedRHS (periodicSeed M k (v i)) ∧
        ∀ n, ∃ z : ℤ, coeff n (periodicSeed M k (v i)) = z) ∧
      span K (Set.range (periodicSeed M k ∘ v)) =
        span K {g | ∃ χ : DirichletCharacter K M, χ.IsPrimitive ∧ g = weighted χ k} := by
  obtain ⟨I,inst,v,li,integ,eq⟩ := integralBasis M
  refine ⟨I,inst,v,integ,fun k => ?_⟩
  have e : span K (Set.range (periodicSeed M k ∘ v)) =
      span K {g | ∃ χ : DirichletCharacter K M, χ.IsPrimitive ∧ g = weighted χ k} := by
    rw [Set.range_comp,← Submodule.map_span,eq,Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨u,⟨χ,h,rfl⟩,rfl⟩
      exact ⟨χ,h,periodicCharacter χ k⟩
    rintro ⟨χ,h,rfl⟩
    exact ⟨_,⟨χ,h,rfl⟩,periodicCharacter χ k⟩
  refine ⟨li.map' _ (LinearMap.ker_eq_bot.mpr (periodicInj k)),fun i => ?_,e⟩
  constructor
  · apply seedSpaceAllowed
    have sub : span K (Set.range (periodicSeed M k ∘ v)) ≤ seedSpace := by
      rw [e]
      apply span_le.mpr
      rintro _ ⟨χ,_,rfl⟩
      exact weightedMem χ k
    exact sub (subset_span (Set.mem_range_self i))
  intro n
  rw [periodicCoeff,zeroExtension]
  split
  · exact ⟨0,by simp⟩
  split
  next h =>
    obtain ⟨z,hz⟩ := (integ i).2 h.unit
    exact ⟨(n:ℤ)^k*z,by simp [hz]⟩
  exact ⟨0,by simp⟩
end ArticleI
