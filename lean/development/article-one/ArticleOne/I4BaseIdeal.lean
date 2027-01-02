import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseOmit
noncomputable section
namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {U C : Region S} {D : MvPolynomial S K} {f : Series}
set_option maxHeartbeats 600000

def formMap (C : Region S) (D : MvPolynomial S K) (x : K) :
    (Erode C D → K) →ₗ[K] MvPolynomial C K :=
  (Fintype.linearCombination K (fun a : C => (X a : MvPolynomial C K))).comp (rowMap C D) -
    Fintype.linearCombination K (fun j : Erode C D => (MvPolynomial.C (x ^ index S j.val) : MvPolynomial C K))

def rowIdeal (C : Region S) (D : MvPolynomial S K) (x : K) :=
  Ideal.span (Set.range fun j : Erode C D => formMap C D x (Pi.single j 1))

theorem form_mem (C : Region S) (D : MvPolynomial S K) (x : K) (c : Erode C D → K) :
    formMap C D x c ∈ rowIdeal C D x := by
  have eq : c = ∑ j, c j • (Pi.single j 1 : Erode C D → K) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq,map_sum]
  apply Ideal.sum_mem
  intro j _
  rw [map_smul,MvPolynomial.smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩)

theorem rowEval (hs : PrimeSet S) (sat : Saturated C) (u : constantCoeff D = 1)
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X)
    (x : K) (y : C → ℂ) (v : Values (translates C f) x y) :
    rowIdeal C D x ≤ RingHom.ker (aeval y : MvPolynomial C K →ₐ[K] ℂ).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  let c : Erode C D → K := Pi.single j 1
  have enc : encodeRegion _ c = monomial j.val 1 := by
    change (∑ a : Erode C D, monomial a.val (c a)) = _
    rw [Finset.sum_eq_single_of_mem j (mem_univ _)]
    · simp [c]
    · intro a _ h
      simp [c,h]
  have r := linearSum v (rowMap C D c)
  rw [← encodedShift hs z,rowRead sat u,enc,opMul hs _ _ z,e,opMonomial,
    VX (indexPos hs j.val).ne'] at r
  have k := r.unique (polynomialSum _ x)
  apply RingHom.mem_ker.mpr
  change aeval y (formMap C D x c) = (0 : ℂ)
  simp only [formMap,LinearMap.sub_apply,LinearMap.comp_apply,Fintype.linearCombination_apply,
    map_sub,map_sum,map_smul,aeval_X,aeval_C,sub_eq_zero]
  rw [Finset.sum_eq_single_of_mem j (mem_univ _) (f := fun i => c i • algebraMap K ℂ (x ^ index S i.val))]
  · simpa [c,Algebra.smul_def,embed] using k
  · intro a _ h
    simp [c,h]

theorem regionIdeal [ExternalInput.Evertse] (arith : I4Dispersa.PureTarget) (hs : PrimeSet S) (sat : Saturated C)
    (u : constantCoeff D = 1) (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S D f = PowerSeries.X) (x : K) (hx : InDisc x) :
    ∃ y : C → ℂ, Values (translates C f) x y ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        ((C.card - (Erode C D).card : ℕ) : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial C K →ₐ[K] ℂ).toRingHom = rowIdeal C D x := by
  obtain ⟨⟨⟨_,y,v,r,k⟩,_⟩,rank⟩ := regionValues arith hs sat u z e x hx
  have kill := rowEval hs sat u z e x y v
  refine ⟨y,v,by rwa [← rank],le_antisymm ?_ kill⟩
  rw [k]
  apply Ideal.span_le.mpr
  rintro _ ⟨b,t,ht,rfl⟩
  have rat : ∑ i, b i • translates C f i ∈ rational := by
    obtain ⟨P,Q,h,_⟩ := ht
    exact ⟨P,Q,h⟩
  have mem : b ∈ LinearMap.range (rowMap C D) := by
    rw [regionKernel hs sat u z e,LinearMap.mem_ker,Fintype.linearCombination_apply]
    have h : cl (∑ i, b i • translates C f i) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr rat
    simpa only [map_sum,map_smul,Function.comp_apply] using h
  obtain ⟨c,rfl⟩ := mem
  have h := form_mem C D x c
  have h1 := RingHom.mem_ker.mp (kill h)
  have h2 := RingHom.mem_ker.mp (killsGenerators v (Ideal.subset_span ⟨_,t,ht,rfl⟩))
  let s := ∑ j : Erode C D, c j * x ^ index S j.val
  have eq : formMap C D x c = affine (rowMap C D c) s := by
    simp [formMap,affine,s,Fintype.linearCombination_apply,MvPolynomial.smul_eq_C_mul,map_sum]
  rw [eq] at h1
  change aeval y (affine (rowMap C D c) s) = (0 : ℂ) at h1
  change aeval y (affine (rowMap C D c) t) = (0 : ℂ) at h2
  simp only [affine,map_sub,aeval_C,sub_eq_zero] at h1 h2
  have st : s = t := embed.injective (h1.symm.trans h2)
  rwa [eq,st] at h

theorem translatedPolynomial (hs : PrimeSet S) (u : constantCoeff D = 1)
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X)
    (U : Region S) (a : U) : PolynomialSolution S (translates U f a) := by
  let M := monomial a.val (1:K)
  have h : translates U f a = applyOp S M f := (opMonomial _ _).symm
  rw [h]
  exact ⟨hs,opNormalized _ z,D,fun h => by simp [h] at u,Polynomial.X ^ index S a.val,
    by rw [← opMul hs _ _ z,mul_comm,opMul hs _ _ z,e]; exact
      (opMonomial a.val PowerSeries.X).trans (VX (indexPos hs a.val).ne')⟩

theorem regionFunctional (hs : PrimeSet S) (sat : Saturated C) (u : constantCoeff D = 1)
    (z : PowerSeries.constantCoeff f = 0) (e : applyOp S D f = PowerSeries.X) :
    R1.functionalDegree (translates C f) = ((C.card - (Erode C D).card : ℕ) : Cardinal) := by
  rw [functional hs (fun a => solution (translatedPolynomial hs u z e C a)),regionRank hs sat u z e]

theorem omittedValues (a3 : A3) (hs : PrimeSet S) (sat : Saturated C)
    (u : constantCoeff D = 1) (z : PowerSeries.constantCoeff f = 0)
    (e : applyOp S D f = PowerSeries.X) (sub : U ⊆ C) (x : K) (hx : InDisc x) :
    Conclusion (translates U f) x ∧ classRank (translates U f) =
      U.card + Module.finrank K (LinearMap.range (omitted C U D)) - (Erode C D).card := by
  exact ⟨a3 S hs x hx _ _ (translatedPolynomial hs u z e U),
    by rw [← regionOmitted hs sat u z e sub,Nat.add_sub_cancel]⟩

end I4Base
