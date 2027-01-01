import PrimitiveReduction

/-! Choose the mixed list directly in the quotient by the span of all
rational one-base solutions, without an effective membership test. -/
noncomputable section
namespace ArticleI
open Submodule
open scoped Classical
variable {S : Alphabet} {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

def rayFamily : Set Series :=
  {u | (∃ T, SolutionOn T u) ∧ rationalCoefficients u ∧ rayEquation u}

def raySpace : Submodule K Classes := span K (cl '' rayFamily)
def rayClass : Series →ₗ[K] (Classes ⧸ raySpace) := raySpace.mkQ.comp cl

theorem finiteRays (v : I → Classes) (hv : ∀ i, v i ∈ raySpace) :
    ∃ (Y : Type) (_ : Fintype Y) (y : Y → Series),
      (∀ j, y j ∈ rayFamily) ∧ LinearIndependent K (cl ∘ y) ∧
        ∀ i, v i ∈ span K (Set.range (cl ∘ y)) := by
  unfold raySpace at hv
  choose A a using fun i => mem_span_finite_of_mem_span (hv i)
  let t := Finset.univ.biUnion A
  have ex (j : t) : ∃ f ∈ rayFamily, cl f = j.val := by
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp j.property
    exact (a i).1 h
  choose u hu using ex
  obtain ⟨Y,b,inj,eq,li⟩ := exists_linearIndependent' K (cl ∘ u)
  let inst : Fintype Y := Fintype.ofInjective b inj
  refine ⟨Y,inst,u ∘ b,fun j => (hu _).1,li,fun i => ?_⟩
  change _ ∈ span K (Set.range ((cl ∘ u) ∘ b))
  rw [eq]
  apply span_mono _ (a i).2
  intro z hz
  let j : t := ⟨z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩⟩
  exact ⟨j,(hu j).2⟩

theorem rayJoin {x : X → Series} {y : Y → Series} (hy : ∀ i, y i ∈ rayFamily)
    (lx : LinearIndependent K (rayClass ∘ x)) (ly : LinearIndependent K (cl ∘ y)) :
    LinearIndependent K (cl ∘ Sum.elim x y) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w e
  rw [Fintype.sum_sum_type] at e
  simp only [Function.comp_apply,Sum.elim_inl,Sum.elim_inr] at e
  have z (i : Y) : raySpace.mkQ (cl (y i)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (subset_span ⟨_,hy i,rfl⟩)
  have ex := congrArg raySpace.mkQ e
  simp only [map_add,map_sum,map_smul,z,smul_zero,Finset.sum_const_zero,add_zero,map_zero] at ex
  have zero := Fintype.linearIndependent_iff.mp lx (w ∘ Sum.inl) ex
  simp only [Function.comp_apply] at zero
  simp only [zero,zero_smul,Finset.sum_const_zero,zero_add] at e
  rintro (i|j)
  · exact zero i
  exact Fintype.linearIndependent_iff.mp ly (w ∘ Sum.inr) e j

theorem splitRays (f : I → Series) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (a : X → I) (y : Y → Series),
      (∀ j, y j ∈ rayFamily) ∧ LinearIndependent K (rayClass ∘ (f ∘ a)) ∧
      LinearIndependent K (cl ∘ y) ∧
      ∀ i, cl (f i) ∈ span K (Set.range (cl ∘ Sum.elim (f ∘ a) y)) := by
  obtain ⟨U,a,inj,eq,li⟩ := exists_linearIndependent' K (rayClass ∘ f)
  let inst : Fintype U := Fintype.ofInjective a inj
  let x := f ∘ a
  have mem (i) : rayClass (f i) ∈ span K (Set.range (rayClass ∘ x)) := by
    change _ ∈ span K (Set.range ((rayClass ∘ f) ∘ a))
    rw [eq]
    exact subset_span ⟨i,rfl⟩
  choose c hc using fun i => (mem_span_range_iff_exists_fun K).mp (mem i)
  let u := fun i => ∑ j, c i j • cl (x j)
  let v := fun i => cl (f i)-u i
  have rem (i) : v i ∈ raySpace := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change raySpace.mkQ (cl (f i)-u i) = 0
    rw [map_sub,sub_eq_zero]
    unfold u
    rw [map_sum]
    simp only [map_smul]
    exact (hc i).symm
  obtain ⟨V,fin,y,hy,ly,inside⟩ := finiteRays v rem
  refine ⟨U,V,inst,fin,a,y,hy,li,ly,fun i => ?_⟩
  let Z := span K (Set.range (cl ∘ Sum.elim x y))
  have a1 : u i ∈ Z := Submodule.sum_mem _ (fun j _ =>
    Submodule.smul_mem _ _ (subset_span ⟨Sum.inl j,rfl⟩))
  have a2 : v i ∈ Z := by
    apply span_mono _ (inside i)
    rintro _ ⟨j,rfl⟩
    exact ⟨Sum.inr j,rfl⟩
  exact (sub_add_cancel (cl (f i)) (u i)) ▸ Z.add_mem a2 a1

omit [Fintype X] in
theorem combinedAlphabet (hs : PrimeSet S) {x : X → Series} {y : Y → Series}
    (hx : ∀ i, SolutionOn S (x i)) (hy : ∀ i, y i ∈ rayFamily) :
    ∃ T : Alphabet, S ⊆ T ∧ ∀ j, SolutionOn T (Sum.elim x y j) := by
  choose D hD using fun j => (hy j).1
  let T := S ∪ Finset.univ.biUnion D
  have ht : PrimeSet T := by
    apply primeUnion hs
    intro p hp
    obtain ⟨i,_,v⟩ := Finset.mem_biUnion.mp hp
    exact (hD i).1 p v
  have ext {U : Alphabet} (sub : U ⊆ T) {g : Series} (sol : SolutionOn U g) :
      SolutionOn T g := by
    obtain ⟨hu,z,P,nz,r⟩ := sol
    exact ⟨ht,z,widen sub P,widenNe sub nz,by rw [widenAction hu ht sub P z];exact r⟩
  refine ⟨T,Finset.subset_union_left,?_⟩
  rintro (i|j)
  · exact ext Finset.subset_union_left (hx i)
  exact ext ((Finset.subset_biUnion_of_mem D (Finset.mem_univ j)).trans
    Finset.subset_union_right) (hD j)

/-- The only remaining construction starts with a nonempty family
independent modulo the full ray span. No enlargement, basis selection
or spanning property is part of this input. -/
def separatedSamples :=
  ∀ (S : Alphabet), PrimeSet S → 3 ≤ S.card → ∀ b : ℕ, 2 ≤ b →
  ∀ (D : MvPolynomial S ℚ), MvPolynomial.constantCoeff (rationalOp D) = 1 →
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] (x : X → Series) (y : Y → Series),
    (∀ i, atomSolution D (x i)) → LinearIndependent K (rayClass ∘ x) →
    (∀ j, y j ∈ rayFamily) → LinearIndependent K (cl ∘ y) →
    ∀ z, Values (Sum.elim x y) (1/(b:K)) z →
      AlgebraicIndependent ℚ (z ∘ (Subtype.val : Set.range (Sum.inr : Y → X ⊕ Y) → X ⊕ Y)) →
      sampleSupply (Sum.elim x y) z (Set.range Sum.inr)

theorem atomConstructionOfSeparation (samples : separatedSamples) : atomConstruction := by
  intro S hs large b hb D unit J _ f hf _
  obtain ⟨U,V,finU,finV,a,y,hy,lx,ly,inside⟩ := splitRays f
  let x := f ∘ a
  have sol (i) := atomSolutionData hs unit (hf (a i))
  obtain ⟨T,sub,good⟩ := combinedAlphabet hs (x:=x) (fun i => (sol i).1) hy
  refine ⟨T,U ⊕ V,inferInstance,Sum.elim x y,Set.range Sum.inr,
    sub,good,?_,?_,rayJoin hy lx ly,inside,?_⟩
  · rintro (i|j)
    · exact (sol i).2
    exact (hy j).2.1
  · rintro _ ⟨j,rfl⟩
    exact (hy j).2.2
  intro z val ai
  by_cases ne : Nonempty U
  · exact samples S hs large b hb D unit U V x y (fun i => hf _) lx hy ly z val ai
  intro P _ mixed
  exfalso
  apply mixed
  rintro (i|j) _
  · exact (ne ⟨i⟩).elim
  exact ⟨j,rfl⟩

theorem reciprocalSeparated (two : TwoPrimes) (ray : rayInput) (samples : separatedSamples) :
    Reciprocal :=
  reciprocalReduction two ray (windowsOfAtoms (atomConstructionOfSeparation samples))
end ArticleI
