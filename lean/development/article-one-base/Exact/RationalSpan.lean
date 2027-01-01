import Exact.RationalCoordinates

/-! Reconstruction in the original alphabet and selection of a finite
independent rational family before the decomposition into rays. -/
noncomputable section
namespace ArticleI
open PowerSeries Submodule
open scoped Classical
variable {S : Alphabet} {f : Series}

theorem finiteRationalSum (hs : PrimeSet S) (hf : SolutionOn S f) :
    ∃ (I : Type) (t : Finset I) (c : I → K) (g : I → Series),
      (∀ i, SolutionOn S (g i)) ∧ (∀ i, rationalCoefficients (g i)) ∧
        ∑ i ∈ t, c i • g i = f := by
  obtain ⟨P,M,k,N,nz,hm,e⟩ := rationalClear hs hf
  let B := Module.Free.chooseBasis ℚ K
  let t := N.support.biUnion fun n => (B.repr (N.coeff n)).support
  let g := fun i => pick (B.coord i) f
  have good (i) : SolutionOn S (g i) := pickSolution hs hf.2.1 (B.coord i) nz hm e
  refine ⟨_,t,B,g,good,fun i n => ⟨_,pickCoeff _ _ _⟩,?_⟩
  apply clearedInjective hs nz hm (k:=k)
  · rw [← coeff_zero_eq_constantCoeff_apply,map_sum,hf.2.1]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul,coeff_zero_eq_constantCoeff_apply,
      (good i).2.1,smul_zero]
  rw [map_sum,e]
  apply PowerSeries.ext
  intro n
  rw [map_sum,Polynomial.coeff_coe]
  have sub : (B.repr (N.coeff n)).support ⊆ t := by
    by_cases h : n ∈ N.support
    · exact Finset.subset_biUnion_of_mem (fun j => (B.repr (N.coeff j)).support) h
    simp [Polynomial.notMem_support_iff.mp h]
  have sum : ∑ i ∈ (B.repr (N.coeff n)).support, (B.repr (N.coeff n)) i • B i = N.coeff n := by
    simpa only [Finsupp.linearCombination_apply,Finsupp.sum] using B.linearCombination_repr (N.coeff n)
  refine Eq.trans ?_ sum
  symm
  refine (Finset.sum_subset sub (f:=fun i => (B.repr (N.coeff n)) i • B i)
    (fun i _ h => by rw [Finsupp.notMem_support_iff.mp h,zero_smul])).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [map_smul,map_smul,pickCleared,e,pickCoeff,Polynomial.coeff_coe,Module.Basis.coord_apply,
    smul_eq_mul,Algebra.smul_def,mul_comm]

theorem rationalSublist (hs : PrimeSet S) {I : Type} [Fintype I] {u : I → Series}
    (hu : ∀ i, SolutionOn S (u i)) :
    ∃ (J : Type) (_ : Fintype J) (g : J → Series),
      (∀ j, SolutionOn S (g j)) ∧ (∀ j, rationalCoefficients (g j)) ∧
      LinearIndependent K (cl ∘ g) ∧
      ∀ i, cl (u i) ∈ span K (Set.range (cl ∘ g)) := by
  let R : Set Classes := {v | ∃ f, SolutionOn S f ∧ rationalCoefficients f ∧ cl f = v}
  have mem (i : I) : cl (u i) ∈ span K R := by
    obtain ⟨J,t,c,g,sol,rat,eq⟩ := finiteRationalSum hs (hu i)
    rw [← eq,map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (subset_span ⟨g j,sol j,rat j,rfl⟩)
  choose A a using fun i => mem_span_finite_of_mem_span (mem i)
  let t := Finset.univ.biUnion A
  have ex (j : t) : ∃ f, SolutionOn S f ∧ rationalCoefficients f ∧ cl f = j.val := by
    obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp j.property
    exact (a i).1 h
  choose v hv using ex
  obtain ⟨J,b,inj,eq,li⟩ := exists_linearIndependent' K (cl ∘ v)
  let inst : Fintype J := Fintype.ofInjective b inj
  refine ⟨J,inst,v ∘ b,fun j => (hv _).1,fun j => (hv _).2.1,li,fun i => ?_⟩
  change _ ∈ span K (Set.range ((cl ∘ v) ∘ b))
  rw [eq]
  apply span_mono _ (a i).2
  intro z hz
  let j : t := ⟨z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩⟩
  exact ⟨j,(hv j).2.2⟩

def rationalIndependentAt (S : Alphabet) (α : K) :=
  ∀ (I : Type) [Fintype I] (g : I → Series), (∀ i, SolutionOn S (g i)) →
    (∀ i, rationalCoefficients (g i)) → LinearIndependent K (cl ∘ g) →
    ∀ z, Values g α z → AlgebraicIndependent ℚ z

theorem rationalSuffices (hs : PrimeSet S) {α : K} (ha : InDisc α)
    (r : rationalIndependentAt S α) : IndependentAt S α := by
  intro I _ f hf li y vals
  obtain ⟨J,inst,g,sol,rat,ind,inside⟩ := rationalSublist hs hf
  let z := fun j => ∑' n, term (g j) (embed α) n
  have v : Values g α z := fun j => (converges (sol j) _ ha.2).of_norm.hasSum
  exact auxiliarySpan vals v li inside (r J g sol rat ind z v)
end ArticleI
