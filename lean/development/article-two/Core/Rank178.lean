import Core.Family177
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
open IntermediateField

namespace II178
open scoped Classical
variable {K : Type} [Field K] [Algebra K ℂ]

theorem rankInd {n : ℕ} (x : Fin n → ℂ) (ind : AlgebraicIndependent K x) :
    Algebra.trdeg K (adjoin K (Set.range x)) = n := by
  let L := adjoin K (Set.range x)
  let y : Fin n → L := fun i => ⟨x i,subset_adjoin K _ (Set.mem_range_self i)⟩
  let R := Algebra.adjoin K (Set.range y)
  have gen : Algebra.IsAlgebraic R L := by
    constructor
    rintro ⟨z,hz⟩
    refine adjoin_induction K (p := fun z hz => IsAlgebraic R (⟨z,hz⟩ : L)) ?_ ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨i,rfl⟩
      exact isAlgebraic_algebraMap (A := L) (⟨y i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : R)
    · intro a
      exact isAlgebraic_algebraMap (A := L) (algebraMap K R a)
    · exact fun _ _ _ _ ha hb => ha.add hb
    · exact fun _ _ ha => ha.inv
    · exact fun _ _ _ _ ha hb => ha.mul hb
  have basis : IsTranscendenceBasis K y :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      ⟨AlgebraicIndependent.of_comp L.val ind,gen⟩
  exact basis.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fin n)

private theorem generate3 {u x z : ℂ} {S : IntermediateField K ℂ} :
    adjoin K (Set.range ![u,x,z]) ≤ S ↔ u ∈ S ∧ x ∈ S ∧ z ∈ S := by
  rw [adjoin_le_iff,Set.range_subset_iff]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2⟩
  · rintro ⟨hu,hx,hz⟩ i
    fin_cases i
    · exact hu
    · exact hx
    · exact hz

private theorem generate2 {u x : ℂ} {S : IntermediateField K ℂ} :
    adjoin K (Set.range ![u,x]) ≤ S ↔ u ∈ S ∧ x ∈ S := by
  rw [adjoin_le_iff,Set.range_subset_iff]
  constructor
  · intro h
    exact ⟨h 0,h 1⟩
  · rintro ⟨hu,hx⟩ i
    fin_cases i
    · exact hu
    · exact hx

private theorem generate1 {x : ℂ} {S : IntermediateField K ℂ} :
    adjoin K (Set.range ![x]) ≤ S ↔ x ∈ S := by
  rw [adjoin_le_iff,Set.range_subset_iff]
  exact ⟨fun h => h 0,fun h i => by fin_cases i; exact h⟩

private theorem recover (S : IntermediateField K ℂ) (y : ℂ) {a : K} (ha : a ≠ 0)
    (hy : algebraMap K ℂ a * y ∈ S) : y ∈ S := by
  have h := S.mul_mem (S.inv_mem (S.algebraMap_mem a)) hy
  rwa [inv_mul_cancel_left₀ (((map_ne_zero (algebraMap K ℂ)).mpr ha))] at h

private theorem same {L M : IntermediateField K ℂ}
    (h : ∀ S, L ≤ S ↔ M ≤ S) : L = M :=
  le_antisymm ((h M).mpr le_rfl) ((h L).mp le_rfl)

theorem rankTwo (x u v : ℂ) (a b r s : K) (tr : Transcendental K x)
    (eu : u = algebraMap K ℂ r + algebraMap K ℂ a*x)
    (ev : v = algebraMap K ℂ s + algebraMap K ℂ b*x) (ha : a ≠ 0) :
    Algebra.trdeg K (adjoin K (Set.range ![u,v])) = 1 := by
  have eq : adjoin K (Set.range ![u,v]) = adjoin K (Set.range ![x]) := by
    apply same
    intro S
    rw [generate2,generate1,eu,ev]
    constructor
    · rintro ⟨hu,_⟩
      apply recover S x ha
      simpa using S.sub_mem hu (S.algebraMap_mem r)
    · intro hx
      exact ⟨S.add_mem (S.algebraMap_mem r) (S.mul_mem (S.algebraMap_mem a) hx),
        S.add_mem (S.algebraMap_mem s) (S.mul_mem (S.algebraMap_mem b) hx)⟩
  rw [eq,rankInd ![x] (algebraicIndependent_unique_type_iff.mpr tr)]
  simp

theorem rankThree (x y z u : ℂ) (a b c r : K) (ind : AlgebraicIndependent K ![x,y,z])
    (e : u = algebraMap K ℂ r + algebraMap K ℂ a*x + algebraMap K ℂ b*y + algebraMap K ℂ c*z) :
    Algebra.trdeg K (adjoin K (Set.range ![u,x,z])) = if b=0 then 2 else 3 := by
  by_cases hb : b = 0
  · have eq : adjoin K (Set.range ![u,x,z]) = adjoin K (Set.range ![x,z]) := by
      apply same
      intro S
      rw [generate3,generate2]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      rw [e,hb,map_zero,zero_mul,add_zero]
      exact S.add_mem (S.add_mem (S.algebraMap_mem r) (S.mul_mem (S.algebraMap_mem a) h.1))
        (S.mul_mem (S.algebraMap_mem c) h.2)
    have sub : AlgebraicIndependent K ![x,z] := by
      have aux := ind.comp (![0,2] : Fin 2 → Fin 3) (by decide)
      have ex : ![x,y,z] ∘ (![0,2] : Fin 2 → Fin 3) = ![x,z] := by
        funext i; fin_cases i <;> rfl
      rwa [ex] at aux
    rw [eq,rankInd _ sub,ite_eq_left hb]
    simp
  · have eq : adjoin K (Set.range ![u,x,z]) = adjoin K (Set.range ![x,y,z]) := by
      apply same
      intro S
      rw [generate3,generate3,e]
      constructor
      · rintro ⟨hu,hx,hz⟩
        refine ⟨hx,recover S y hb ?_,hz⟩
        simpa using S.sub_mem (S.sub_mem hu (S.mul_mem (S.algebraMap_mem c) hz))
          (S.add_mem (S.algebraMap_mem r) (S.mul_mem (S.algebraMap_mem a) hx))
      · rintro ⟨hx,hy,hz⟩
        exact ⟨S.add_mem (S.add_mem (S.add_mem (S.algebraMap_mem r)
          (S.mul_mem (S.algebraMap_mem a) hx)) (S.mul_mem (S.algebraMap_mem b) hy))
          (S.mul_mem (S.algebraMap_mem c) hz),hx,hz⟩
    rw [eq,rankInd _ ind,ite_eq_right hb]
    simp

end II178
