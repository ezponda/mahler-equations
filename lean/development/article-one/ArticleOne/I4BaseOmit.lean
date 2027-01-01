import ArticleOne.I4BaseRegion
noncomputable section
namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {U C : Region S} {D : MvPolynomial S K} {f : Series}

def restrictCoords (h : U ⊆ C) : (C → K) →ₗ[K] (U → K) where
  toFun c a := c ⟨a.val,h a.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def omitted (C U : Region S) (D : MvPolynomial S K) :=
  (restrictCoords (show C \ U ⊆ C from sdiff_subset)).comp (rowMap C D)

theorem omitOfRange (hs : PrimeSet S) (z : PowerSeries.constantCoeff f = 0)
    (ker : LinearMap.range (rowMap C D) =
      LinearMap.ker (Fintype.linearCombination K (cl ∘ translates C f)))
    (inj : Function.Injective (rowMap C D))
    (sub : U ⊆ C) :
    classRank (translates U f) + (Erode C D).card =
      U.card + Module.finrank K (LinearMap.range (omitted C U D)) := by
  let R := rowMap C D
  let H := omitted C U D
  let A (B : Region S) := Fintype.linearCombination K (cl ∘ translates B f)
  let F := (restrictCoords sub).comp (R.comp (LinearMap.ker H).subtype)
  have extF (x : LinearMap.ker H) : encodeRegion U (F x) = encodeRegion C (R x.val) := by
    have supp : (encodeRegion C (R x.val)).support ⊆ U := by
      intro a ha
      have ac := encodeSupport _ ha
      by_contra au
      let j : ↥(C \ U) := ⟨a,mem_sdiff.mpr ⟨ac,au⟩⟩
      have hz := congrFun (LinearMap.mem_ker.mp x.property) j
      exact mem_support_iff.mp ha ((readRegion (R x.val) ⟨a,ac⟩).trans hz)
    have h : F x = fun a : U => (encodeRegion C (R x.val)).coeff a.val :=
      funext fun a => (readRegion (R x.val) ⟨a.val,sub a.property⟩).symm
    rw [h,decode supp]
  have fi : Function.Injective F := by
    intro x y h
    apply Subtype.ext
    apply inj
    apply encodeInjective
    change encodeRegion C (R x.val) = encodeRegion C (R y.val)
    rw [← extF,h,extF]
  have compute (B : Region S) (v : B → K) :
      A B v = cl (applyOp S (encodeRegion B v) f) := by
    unfold A
    rw [Fintype.linearCombination_apply,encodedShift hs z,map_sum]
    simp only [map_smul,Function.comp_apply]
  have full : LinearMap.range R = LinearMap.ker (A C) := ker
  have ra : LinearMap.range F = LinearMap.ker (A U) := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      rw [LinearMap.mem_ker,compute,extF,← compute,← LinearMap.mem_ker,← full]
      exact LinearMap.mem_range_self _ _
    · intro hv
      let c (a : C) := (encodeRegion U v).coeff a.val
      have hc : encodeRegion C c = encodeRegion U v := decode ((encodeSupport v).trans sub)
      have m : c ∈ LinearMap.range R := by
        rw [full,LinearMap.mem_ker,compute,hc,← compute]
        exact hv
      obtain ⟨b,hb⟩ := m
      have zero : b ∈ LinearMap.ker H := by
        rw [LinearMap.mem_ker]
        funext a
        change R b ⟨a.val,(mem_sdiff.mp a.property).1⟩ = 0
        rw [hb]
        exact notMem_support_iff.mp (fun t => (mem_sdiff.mp a.property).2 (encodeSupport v t))
      refine ⟨⟨b,zero⟩,encodeInjective U ?_⟩
      rw [extF]
      exact (congrArg (encodeRegion C) hb).trans hc
  have a := (A U).finrank_range_add_finrank_ker
  have b := H.finrank_range_add_finrank_ker
  rw [← ra,LinearMap.finrank_range_of_inj fi,Module.finrank_pi,Fintype.card_coe] at a
  unfold A at a
  rw [Fintype.range_linearCombination] at a
  rw [Module.finrank_pi,Fintype.card_coe] at b
  unfold classRank
  change _ = _ + Module.finrank K (LinearMap.range H)
  omega
theorem regionOmitted (hs : PrimeSet S) (sat : Saturated C) (u : constantCoeff D = 1)
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X)
    (sub : U ⊆ C) :
    classRank (translates U f) + (Erode C D).card =
      U.card + Module.finrank K (LinearMap.range (omitted C U D)) :=
  omitOfRange hs z (regionKernel hs sat u z e) (rowInj sat u) sub
end I4Base
