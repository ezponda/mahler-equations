import ArticleOne.I4DescensoScalarCells
import ArticleOne.I4DescensoRows

namespace I4Descenso.Fib
open ArticleI Finset Submodule
open scoped Classical
noncomputable section

/-- The order-zero basis at a conductor spans the unit-fibre kernel itself. -/
theorem chosenFibreSpan (m : ℕ) [NeZero m] :
    span ArticleI.K (Set.range (chosenSeeds m).v) = fibreSpace m := by
  let L := periodicSeed m 0
  have inj := periodicInj (M := m) 0
  apply Submodule.map_injective_of_injective inj
  rw [map_span,← Set.range_comp,(chosenSeeds m).good 0 |>.2.2, ← primitiveFibreSpace,map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨χ,h,rfl⟩
    exact ⟨_,⟨χ,h,rfl⟩,periodicCharacter χ 0⟩
  · rintro ⟨_,⟨χ,h,rfl⟩,rfl⟩
    exact ⟨χ,h,periodicCharacter χ 0⟩

private theorem chosenIndex (m : ℕ) [NeZero m] (f : (ZMod m)ˣ → ArticleI.K)
    (hf : f ∈ fibreSpace m) (nz : f ≠ 0) : Nonempty (chosenSeeds m).I := by
  by_contra h
  have empty : Set.range (chosenSeeds m).v = ∅ := by
    ext x
    exact ⟨fun ⟨i,_⟩ => (h ⟨i⟩).elim,False.elim⟩
  rw [← chosenFibreSpan,empty,span_empty,mem_bot] at hf
  exact nz hf

private theorem unitsOne : Subsingleton (ZMod 1)ˣ :=
  Fintype.card_le_one_iff_subsingleton.mp (by rw [ZMod.card_units_eq_totient]; decide)

private theorem unitsTwo : Subsingleton (ZMod 2)ˣ :=
  Fintype.card_le_one_iff_subsingleton.mp (by rw [ZMod.card_units_eq_totient]; decide)

private theorem unitsFour_ne : (1 : (ZMod 4)ˣ) ≠ -1 := by
  intro h
  exact (by decide : (1 : ZMod 4) ≠ -1) (congrArg Units.val h)

private theorem unitsFour_univ : (univ : Finset (ZMod 4)ˣ) = {1,-1} := by
  apply Finset.eq_of_subset_of_card_le (s := ({1,-1} : Finset (ZMod 4)ˣ)) (t := univ) (subset_univ _)
  rw [card_univ,ZMod.card_units_eq_totient,card_insert_of_notMem (by simpa using unitsFour_ne),card_singleton]
  decide

private theorem unitsFour_cases (j : (ZMod 4)ˣ) : j = 1 ∨ j = -1 := by
  have hj : j ∈ (univ : Finset (ZMod 4)ˣ) := mem_univ _
  rwa [unitsFour_univ,mem_insert,mem_singleton] at hj

private theorem fibreFour (f : (ZMod 4)ˣ → ArticleI.K) :
    f ∈ fibreSpace 4 ↔ f (-1) = -f 1 := by
  constructor
  · intro h
    change ∀ d : ℕ, ∀ h : d ∣ 4, d < 4 → ∀ i : (ZMod d)ˣ,
      ∑ j : (ZMod 4)ˣ with ZMod.unitsMap h j = i, f j = 0 at h
    let _ := unitsOne
    have e := h 1 (one_dvd _) (by decide) 1
    have all (j : (ZMod 4)ˣ) : ZMod.unitsMap (one_dvd 4) j = 1 := Subsingleton.elim _ _
    simp [all,unitsFour_univ,unitsFour_ne] at e
    linear_combination e
  · intro h d hd lt i
    have dp := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 4)
    have small : d = 1 ∨ d = 2 := by
      interval_cases d <;> first | decide | norm_num at hd
    have subs : Subsingleton (ZMod d)ˣ := by
      rcases small with rfl|rfl <;> first | exact unitsOne | exact unitsTwo
    have all (j : (ZMod 4)ˣ) : ZMod.unitsMap hd j = i := Subsingleton.elim _ _
    simp [all,unitsFour_univ,unitsFour_ne,h]

private theorem chosenNonzero (m : ℕ) [NeZero m] (j : (chosenSeeds m).I) :
    (chosenSeeds m).v j ≠ 0 := by
  intro h
  exact ((chosenSeeds m).good 0).1.ne_zero j (by
    simp [Function.comp_apply,h])

/-- The conductor-one basis contains a nonzero constant seed. -/
theorem lambertKind : ∃ a : BasisSeed, a.g = 1 ∧ a.k = 0 ∧
    ∃ c : ℚ, c ≠ 0 ∧ ∀ n : ℕ, a.entry (n : ZMod a.g) = c := by
  let f : (ZMod 1)ˣ → ArticleI.K := fun _ => 1
  have hf : f ∈ fibreSpace 1 := by
    intro d hd lt
    have pos := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 1)
    omega
  have hfn : f ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  obtain ⟨j⟩ := chosenIndex 1 f hf hfn
  let a : BasisSeed := {g := 1, i := j, k := 0}
  let c := a.entry (1 : ZMod 1)
  have hc : c ≠ 0 := by
    intro e
    have ee := a.cast (1 : ZMod 1)
    change (c:ℂ) = _ at ee
    rw [e,Rat.cast_zero] at ee
    have hz := embed.injective (ee.symm.trans (map_zero embed).symm)
    have z : (chosenSeeds 1).v j 1 = 0 := by
      simpa [a,zeroExtension] using hz
    apply chosenNonzero 1 j
    funext u
    let _ := unitsOne
    rw [Subsingleton.elim u 1]
    exact z
  refine ⟨a,rfl,rfl,c,hc,fun n => ?_⟩
  change a.entry (n : ZMod 1) = a.entry 1
  rw [Subsingleton.elim (n : ZMod 1) 1]

/-- At conductor four the two unit values are opposites. -/
theorem characterFourKind : ∃ a : BasisSeed, a.g = 4 ∧ a.k = 0 ∧
    ∃ c : ℚ, c ≠ 0 ∧ ∀ n : ℕ,
      a.entry (n : ZMod a.g) = if n % 4 = 1 then c else if n % 4 = 3 then -c else 0 := by
  let f : (ZMod 4)ˣ → ArticleI.K := fun u => if u = 1 then 1 else -1
  have hf : f ∈ fibreSpace 4 := (fibreFour f).mpr (by simp [f,Ne.symm unitsFour_ne])
  have hfn : f ≠ 0 := fun h => (one_ne_zero : (1:ArticleI.K) ≠ 0) (by simpa [f] using congrFun h 1)
  obtain ⟨j⟩ := chosenIndex 4 f hf hfn
  let a : BasisSeed := {g := 4, i := j, k := 0}
  let c := a.entry (1 : ZMod 4)
  have neg := (fibreFour _).mp ((chosenSeeds 4).integral j).1
  have hc : c ≠ 0 := by
    intro e
    have ee := a.cast (1 : ZMod 4)
    change (c:ℂ) = _ at ee
    rw [e,Rat.cast_zero] at ee
    have hz := embed.injective (ee.symm.trans (map_zero embed).symm)
    have z : (chosenSeeds 4).v j 1 = 0 := by simpa [a,zeroExtension] using hz
    apply chosenNonzero 4 j
    funext u
    rcases unitsFour_cases u with rfl|rfl
    · exact z
    · rw [neg,z,neg_zero]
      rfl
  have entryNeg : a.entry (-1 : ZMod 4) = -c := by
    apply Rat.cast_injective (α := ℂ)
    rw [a.cast,Rat.cast_neg]
    change embed (zeroExtension ((chosenSeeds 4).v j) (-1)) = -(c:ℂ)
    have e : (c:ℂ) = embed ((chosenSeeds 4).v j 1) := by
      simpa [c,a,zeroExtension] using a.cast (1 : ZMod 4)
    rw [e,← map_neg,← neg]
    congr 1
    unfold zeroExtension
    rw [dite_eq_left (show IsUnit (-1 : ZMod 4) from (show (↑(-1 : (ZMod 4)ˣ) : ZMod 4) = -1 from rfl) ▸ (-1 : (ZMod 4)ˣ).isUnit)]
    congr 1
    apply Units.ext
    exact IsUnit.unit_spec _
  refine ⟨a,rfl,rfl,c,hc,?_⟩
  intro n
  have cast (k : ℕ) (hk : n % 4 = k) : (n : ZMod 4) = k := by
    rw [← ZMod.natCast_mod n 4,hk]
  by_cases e : n % 4 = 1
  · simp only [e]
    change a.entry (n : ZMod 4) = c
    rw [cast 1 e,Nat.cast_one]
  by_cases e' : n % 4 = 3
  · rw [ite_eq_right e,ite_eq_left e']
    change a.entry (n : ZMod 4) = -c
    rw [cast 3 e']
    exact entryNeg
  rw [ite_eq_right e,ite_eq_right e']
  change a.entry (n : ZMod 4) = 0
  have hn : ¬ IsUnit (n : ZMod 4) := by
    intro h
    have read := h.unit_spec
    have val := congrArg ZMod.val read
    rcases unitsFour_cases h.unit with f|f <;> rw [f] at val
    · have h1 : ZMod.val (1 : ZMod 4) = 1 := by decide
      exact e (by simpa [h1] using val.symm)
    · have h3 : ZMod.val (-1 : ZMod 4) = 3 := by decide
      exact e' (by simpa [h3] using val.symm)
  exact dite_eq_right hn

end
end I4Descenso.Fib
