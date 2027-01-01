import IntegralBasis
import Exact.WindowEndpoint
import Exact.FunctionalRank

/-! A common rational unit operator and an independent sublist with a
single dilated integral seed on each right-hand side. -/
noncomputable section
namespace ArticleI
open PowerSeries Submodule
open scoped Classical
variable {S : Alphabet} {f : Series}

structure SeedBasis (m : ℕ) [NeZero m] where
  I : Type
  finite : Fintype I
  v : I → (ZMod m)ˣ → K
  integral : ∀ i, v i ∈ integralColumns m
  good : ∀ k : ℕ,
    LinearIndependent K (periodicSeed m k ∘ v) ∧
    (∀ i, AllowedRHS (periodicSeed m k (v i)) ∧
      ∀ n, ∃ z : ℤ, coeff n (periodicSeed m k (v i)) = z) ∧
    span K (Set.range (periodicSeed m k ∘ v)) =
      span K {g | ∃ χ : DirichletCharacter K m, χ.IsPrimitive ∧ g = weighted χ k}

def chosenSeeds (m : ℕ) [NeZero m] : SeedBasis m :=
  Classical.choice (by
    obtain ⟨I,h,v,a,b⟩ := integralSeedBasis m
    exact ⟨⟨I,h,v,a,b⟩⟩)

def integralAtoms : Set Series :=
  {u | ∃ d : ℕ, 0 < d ∧ ∃ g : Series, u = V d g ∧
    (g = basisSeed none ∨ ∃ (m : ℕ) (_ : NeZero m) (k : ℕ) (i : (chosenSeeds m).I),
      g = periodicSeed m k ((chosenSeeds m).v i))}

theorem atomData {u : Series} (hu : u ∈ integralAtoms) :
    u ∈ seedSpace ∧ rationalCoefficients u := by
  obtain ⟨d,hd,g,rfl,hg⟩ := hu
  have h : g ∈ seedSpace ∧ ∀ n, ∃ z : ℤ, coeff n g = z := by
    rcases hg with rfl|⟨m,hm,k,i,rfl⟩
    · refine ⟨seedMem _,fun n => ?_⟩
      rw [basisSeed,seedSequence,impulseSeed,coeff_X]
      split
      · exact ⟨1,by simp⟩
      exact ⟨0,by simp⟩
    obtain ⟨a,b⟩ := ((chosenSeeds m).good k).2.1 i
    exact ⟨rationalSeedSpace a,b⟩
  refine ⟨dilateMem hd h.1,fun n => ?_⟩
  rw [V,coeff_mk]
  split
  · obtain ⟨z,e⟩ := h.2 (n/d)
    exact ⟨z,by rw [e,map_intCast]⟩
  exact ⟨0,by simp⟩

theorem atomsSpan : span K integralAtoms = seedSpace := by
  refine le_antisymm (span_le.mpr fun _ h => (atomData h).1) (span_le.mpr ?_)
  rintro _ ⟨d,hd,a,rfl⟩
  cases a with
  | none => exact subset_span ⟨d,hd,_,rfl,Or.inl rfl⟩
  | some a =>
    have : NeZero a.level := ⟨a.positive.ne'⟩
    let B := chosenSeeds a.level
    let v := periodicSeed a.level a.weight ∘ B.v
    have mem : seed (seedSequence (some a)) ∈ span K (Set.range v) := by
      unfold v
      rw [(B.good a.weight).2.2]
      apply subset_span
      refine ⟨a.χ,a.primitive,?_⟩
      ext n
      simp [weighted,seed,seedSequence,labelValue]
    rw [Vexpand hd.ne']
    let E : Series →ₗ[K] Series := (PowerSeries.expand d hd.ne').toLinearMap
    change E _ ∈ _
    refine (show (span K (Set.range v)).map E ≤ span K integralAtoms from ?_) ⟨_,mem,rfl⟩
    rw [Submodule.map_span]
    apply span_le.mpr
    rintro _ ⟨u,⟨i,rfl⟩,rfl⟩
    exact subset_span ⟨d,hd,v i,(Vexpand hd.ne' _).symm,Or.inr ⟨a.level,this,a.weight,i,rfl⟩⟩

theorem pickSeedSpace (φ : K →ₗ[ℚ] ℚ) (hf : f ∈ seedSpace) : pick φ f ∈ seedSpace := by
  rw [← atomsSpan] at hf
  suffices ∀ c : K, pick φ (c • f) ∈ seedSpace by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨mem,rat⟩ := atomData hu
    intro c
    have e : pick φ (c • u) = (algebraMap ℚ K (φ c)) • u := by
      ext n
      obtain ⟨q,hq⟩ := rat n
      rw [pickCoeff,map_smul (coeff n),map_smul (coeff n),hq,smul_eq_mul,smul_eq_mul,mul_comm c,
        ← Algebra.smul_def,map_smul,smul_eq_mul,map_mul,mul_comm]
    rw [e]
    exact seedSpace.smul_mem _ mem
  | zero =>
    intro c
    have h : pick φ 0 = 0 := by ext n;simp [pickCoeff]
    simp [h]
  | add u v _ _ a b =>
    intro c
    have h : pick φ (c • (u+v)) = pick φ (c • u) + pick φ (c • v) := by
      ext n
      rw [smul_add,pickCoeff,map_add,map_add,map_add,map_add,pickCoeff,pickCoeff]
    rw [h]
    exact seedSpace.add_mem (a _) (b _)
  | smul a u _ h =>
    intro c
    rw [smul_smul]
    exact h _

def rationalProjection (P : MvPolynomial S K) (φ : K →ₗ[ℚ] ℚ) : MvPolynomial S ℚ :=
  ∑ a ∈ P.support, MvPolynomial.monomial a (φ (P.coeff a))

theorem projectionCoeff (P : MvPolynomial S K) (φ : K →ₗ[ℚ] ℚ) (a : S →₀ ℕ) :
    (rationalProjection P φ).coeff a = φ (P.coeff a) := by
  simp only [rationalProjection,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  by_cases ha : a ∈ P.support
  · simp [ha]
  simp [ha,MvPolynomial.notMem_support_iff.mp ha]

theorem commonRationalUnit (hs : PrimeSet S) {I : Type} [Fintype I] {g : I → Series}
    (sol : ∀ i, SolutionOn S (g i)) (rat : ∀ i, rationalCoefficients (g i)) :
    ∃ D : MvPolynomial S ℚ, MvPolynomial.constantCoeff (rationalOp D) = 1 ∧
      ∀ i, applyOp S (rationalOp D) (g i) ∈ span K integralAtoms := by
  obtain ⟨P,hP,h⟩ := commonOperator hs sol
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ hP
  let D := rationalOp (rationalProjection P φ)
  have e (a) : D.coeff a = algebraMap ℚ K (φ (P.coeff a)) := by
    unfold D rationalOp
    rw [
      MvPolynomial.coeff_map,projectionCoeff]
  have sub : D.support ⊆ P.support := by
    intro a ha
    by_contra x
    exact MvPolynomial.mem_support_iff.mp ha (by rw [e,MvPolynomial.notMem_support_iff.mp x,map_zero,map_zero])
  refine ⟨rationalProjection P φ,?_,fun i => ?_⟩
  · rw [MvPolynomial.constantCoeff_eq] at hφ
    change MvPolynomial.constantCoeff D = 1
    rw [MvPolynomial.constantCoeff_eq,e,hφ,map_one]
  rw [atomsSpan]
  have eq : applyOp S D (g i) = pick φ (applyOp S P (g i)) := by
    apply PowerSeries.ext;intro n
    rw [pickCoeff,applyOp,applyOp,map_sum,map_sum,map_sum,map_sum]
    refine (Finset.sum_subset (f:=fun a => coeff n (D.coeff a • V (index S a) (g i))) sub (fun a _ x => by
      rw [MvPolynomial.notMem_support_iff.mp x,zero_smul,map_zero])).trans ?_
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul (coeff n),map_smul (coeff n),e,V,coeff_mk]
    split
    · obtain ⟨q,hq⟩ := rat i (n/index S a)
      rw [hq,smul_eq_mul,smul_eq_mul,mul_comm (P.coeff a),← Algebra.smul_def q,map_smul,
        smul_eq_mul,map_mul,mul_comm]
    simp
  rw [show applyOp S (rationalOp (rationalProjection P φ)) (g i) = _ from eq]
  exact pickSeedSpace φ (rationalSeedSpace (h i))

def atomSolution (D : MvPolynomial S ℚ) (u : Series) :=
  constantCoeff u = 0 ∧ applyOp S (rationalOp D) u ∈ integralAtoms

theorem atomSolutionData (hs : PrimeSet S) {D : MvPolynomial S ℚ}
    (unit : MvPolynomial.constantCoeff (rationalOp D) = 1) (a : atomSolution D f) :
    SolutionOn S f ∧ rationalCoefficients f := by
  obtain ⟨mem,rat⟩ := atomData a.2
  have nz : rationalOp D ≠ 0 := by intro e;rw [e,map_zero] at unit;exact zero_ne_one unit
  refine ⟨⟨hs,a.1,rationalOp D,nz,seedSpaceAllowed mem⟩,?_⟩
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1:K) ≠ 0)
  have fixed : pick φ (applyOp S (rationalOp D) f) = applyOp S (rationalOp D) f := by
    apply PowerSeries.ext
    intro n
    obtain ⟨q,hq⟩ := rat n
    have e : φ (algebraMap ℚ K q) = q := by
      simpa [Algebra.smul_def,hφ] using φ.map_smul q (1:K)
    rw [pickCoeff,hq,e]
  have eq : pick φ f = f := by
    apply clearedInjective hs nz (M:=1) (k:=0) (by decide) ((pickZero φ a.1).trans a.1.symm)
    rw [pickCleared,clearedApply,periodFactor,← pickPeriod,fixed]
  rw [← eq]
  exact fun n => ⟨_,pickCoeff _ _ _⟩

theorem atomLift (hs : PrimeSet S) {D : MvPolynomial S ℚ}
    (unit : MvPolynomial.constantCoeff (rationalOp D) = 1) {u : Series}
    (hu : u ∈ span K integralAtoms) :
    ∃ g : Series, g ∈ span K {v | atomSolution D v} ∧ constantCoeff g = 0 ∧
      applyOp S (rationalOp D) g = u := by
  obtain ⟨E,e⟩ := opLinear hs (rationalOp D)
  induction hu using Submodule.span_induction with
  | mem u hu =>
    have inv : IsUnit (rationalOp D : RowRing S) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq,unit]
      exact isUnit_one
    have h := seedSpaceAllowed (atomData hu).1
    obtain ⟨g,z,eq⟩ := (profileCriterion hs (rationalOp D) u h.1).mpr
      (fun i => inv.dvd)
    exact ⟨g,subset_span ⟨z,eq.symm ▸ hu⟩,z,eq⟩
  | zero => exact ⟨0,zero_mem _,map_zero _,by rw [← e,map_zero]⟩
  | add u v _ _ a b =>
    obtain ⟨x,hx,zx,ex⟩ := a
    obtain ⟨y,hy,zy,ey⟩ := b
    exact ⟨x+y,Submodule.add_mem _ hx hy,by rw [map_add,zx,zy,zero_add],
      by rw [← e,map_add,e,e,ex,ey]⟩
  | smul a u _ h =>
    obtain ⟨x,hx,zx,ex⟩ := h
    exact ⟨a • x,Submodule.smul_mem _ a hx,by
      rw [← coeff_zero_eq_constantCoeff_apply,map_smul,coeff_zero_eq_constantCoeff_apply,zx,smul_zero],
      by rw [← e,map_smul,e,ex]⟩

theorem atomSublist (hs : PrimeSet S) {I : Type} [Fintype I] {u : I → Series}
    (hu : ∀ i, SolutionOn S (u i)) (rat : ∀ i, rationalCoefficients (u i)) :
    ∃ (D : MvPolynomial S ℚ) (J : Type) (_ : Fintype J) (g : J → Series),
      MvPolynomial.constantCoeff (rationalOp D) = 1 ∧ (∀ j, atomSolution D (g j)) ∧
      LinearIndependent K (cl ∘ g) ∧
      ∀ i, cl (u i) ∈ span K (Set.range (cl ∘ g)) := by
  obtain ⟨D,unit,h⟩ := commonRationalUnit hs hu rat
  have nz : rationalOp D ≠ 0 := by intro e;rw [e,map_zero] at unit;exact zero_ne_one unit
  let R := {v | atomSolution D v}
  have mem (i : I) : u i ∈ span K R := by
    obtain ⟨g,m,z,e⟩ := atomLift hs unit (h i)
    rwa [uniqueness hs nz (z.trans (hu i).2.1.symm) e] at m
  choose A a using fun i => mem_span_finite_of_mem_span (mem i)
  let t := Finset.univ.biUnion A
  let v : t → Series := Subtype.val
  have hv (j : t) : atomSolution D (v j) := by
    obtain ⟨i,_,x⟩ := Finset.mem_biUnion.mp j.property
    exact (a i).1 x
  obtain ⟨J,b,inj,eq,li⟩ := exists_linearIndependent' K (cl ∘ v)
  let inst : Fintype J := Fintype.ofInjective b inj
  refine ⟨D,J,inst,v ∘ b,unit,fun j => hv _,li,fun i => ?_⟩
  change _ ∈ span K (Set.range ((cl ∘ v) ∘ b))
  rw [eq,Set.range_comp,← Submodule.map_span]
  refine ⟨u i,span_mono ?_ (a i).2,rfl⟩
  intro z hz
  exact ⟨⟨z,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩⟩,rfl⟩

/-- Only families with a common rational denominator of constant 1 and
one integral dilated seed per right-hand side are needed as input. -/
def atomConstruction :=
  ∀ (S : Alphabet), PrimeSet S → 3 ≤ S.card → ∀ b : ℕ, 2 ≤ b →
  ∀ (D : MvPolynomial S ℚ), MvPolynomial.constantCoeff (rationalOp D) = 1 →
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, atomSolution D (f i)) →
    LinearIndependent K (cl ∘ f) →
    ∃ (T : Alphabet) (J : Type) (_ : Fintype J) (g : J → Series) (rays : Set J),
      S ⊆ T ∧ (∀ j, SolutionOn T (g j)) ∧ (∀ j, rationalCoefficients (g j)) ∧
      (∀ j ∈ rays, rayEquation (g j)) ∧ LinearIndependent K (cl ∘ g) ∧
      (∀ i, cl (f i) ∈ Submodule.span K (Set.range (cl ∘ g))) ∧
      ∀ z, Values g (1/(b:K)) z →
        AlgebraicIndependent ℚ (z ∘ (Subtype.val : rays → J)) → sampleSupply g z rays

theorem windowsOfAtoms (a : atomConstruction) : windowConstruction := by
  intro S hs large b hb I _ f sol rat _
  obtain ⟨D,U,inst,u,unit,good,li,mem⟩ := atomSublist hs sol rat
  obtain ⟨T,J,ft,g,rays,sub,v,r,w,e,z,m⟩ := a S hs large b hb D unit U u good li
  refine ⟨T,J,ft,g,rays,sub,v,r,w,e,fun i => ?_,m⟩
  refine (show span K (Set.range (cl ∘ u)) ≤ span K (Set.range (cl ∘ g)) from ?_) (mem i)
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact z j

theorem constructionIff : windowConstruction ↔ atomConstruction := by
  refine ⟨?_,windowsOfAtoms⟩
  intro make S hs large b hb D unit I inst f h li
  exact make S hs large b hb I f (fun i => (atomSolutionData hs unit (h i)).1)
    (fun i => (atomSolutionData hs unit (h i)).2) li
end ArticleI
