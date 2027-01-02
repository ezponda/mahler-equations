import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseValuationSymbol

noncomputable section
namespace I4Base.Valuation
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I]

private def seedLabels : Labels := {some SeedBox.conductorOne}

private instance : Unique seedLabels where
  default := ⟨some SeedBox.conductorOne,mem_singleton_self _⟩
  uniq i := Subtype.ext (mem_singleton.mp i.property)

theorem valuationAction (hs : PrimeSet S) (P : MvPolynomial S K) :
    Operators.action hs (fun _ : seedLabels => valuationSymbol P) = valuationSeries P := by
  rw [valuationSeries_action hs P, Operators.action, Fintype.sum_unique]
  rfl

theorem valuationSolution (hs : PrimeSet S) (P : MvPolynomial S K) :
    SolutionOn S (valuationSeries P) := by
  rw [← valuationAction hs P]
  exact Operators.solutions hs (fun _ : Unit => fun _ : seedLabels => valuationSymbol P)
    (fun _ _ => valuationSymbol_regular P) ()

theorem valuationRational (hs : PrimeSet S) (P : MvPolynomial S K) :
    valuationSeries P ∈ rational ↔ ∃ c : K, P = C c := by
  have t := Operators.actionCriterion hs (fun _ : Unit => fun _ : seedLabels => valuationSymbol P)
    (fun _ _ => valuationSymbol_regular P) (fun _ => 1)
  simpa only [Fintype.sum_unique,one_smul,valuationAction,forall_const,valuationSymbol_polynomial] using t

def valuationSeriesLinear : MvPolynomial S K →ₗ[K] Series where
  toFun := valuationSeries
  map_add' P Q := by
    ext1 n
    by_cases h : n = 0 <;> simp [valuationSeries,h]
  map_smul' c P := by
    ext1 n
    by_cases h : n = 0 <;> simp [valuationSeries,h]

def constants (S : Alphabet) : Submodule K (MvPolynomial S K) :=
  LinearMap.range (Algebra.linearMap K (MvPolynomial S K))

def weightClasses (S : Alphabet) := MvPolynomial S K ⧸ constants S

def valuationClassMap : MvPolynomial S K →ₗ[K] Classes := cl.comp valuationSeriesLinear

theorem valuationClassMap_ker (hs : PrimeSet S) : (valuationClassMap (S := S)).ker = constants S := by
  ext P
  rw [LinearMap.mem_ker]
  change rational.mkQ (valuationSeries P) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,valuationRational hs]
  simp only [constants,LinearMap.mem_range,Algebra.linearMap_apply,algebraMap_eq]
  exact exists_congr fun _ => eq_comm

def weightRank (P : I → MvPolynomial S K) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range ((constants S).mkQ ∘ P)))

theorem valuationClassRank (hs : PrimeSet S) (P : I → MvPolynomial S K) :
    classRank (valuationSeries ∘ P) = weightRank P := by
  let G := Fintype.linearCombination K (cl ∘ valuationSeries ∘ P)
  let H := Fintype.linearCombination K ((constants S).mkQ ∘ P)
  have eg (c : I → K) : G c = valuationClassMap (∑ i, c i • P i) := by
    simp [G,Fintype.linearCombination_apply,valuationClassMap,valuationSeriesLinear,map_sum,map_smul]
  have eh (c : I → K) : H c = (constants S).mkQ (∑ i, c i • P i) := by
    simp [H,Fintype.linearCombination_apply,map_sum,map_smul]
  have k : G.ker = H.ker := by
    ext c
    rw [LinearMap.mem_ker,LinearMap.mem_ker,eg,eh,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,
      ← valuationClassMap_ker hs,LinearMap.mem_ker]
  have dg := G.finrank_range_add_finrank_ker
  have dh := H.finrank_range_add_finrank_ker
  rw [k] at dg
  unfold classRank weightRank
  rw [← Fintype.range_linearCombination, ← Fintype.range_linearCombination]
  exact Nat.add_right_cancel (dg.trans dh.symm)

def valuationValue (P : MvPolynomial S K) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if n = 0 then 0 else
    embed (eval (fun p : S => (n.factorization p.val : K)) P) * z^n

theorem valuationValue_eq_germ (P : MvPolynomial S K) (z : ℂ) :
    valuationValue P z = germ (valuationSeries P) z := by
  unfold valuationValue germ
  apply tsum_congr
  intro n
  by_cases h : n = 0 <;> simp [term,valuationSeries,h]

def reciprocalValue (P : MvPolynomial S K) (b : ℕ) : ℂ :=
  valuationValue P (1/(b:ℂ))

theorem reciprocalValue_eq_sum (P : MvPolynomial S K) (b : ℕ) :
    reciprocalValue P b = ∑' n : ℕ+,
      embed (eval (fun p : S => (n.val.factorization p.val : K)) P) / (b : ℂ)^n.val := by
  let f (n : ℕ) :=
    if n = 0 then 0 else embed (eval (fun p : S => (n.factorization p.val : K)) P) * (1/(b:ℂ))^n
  have supp : Function.support f ⊆ {n : ℕ | 0 < n} := by
    intro n hn
    change 0 < n
    by_contra h
    have z : n = 0 := by omega
    exact hn (by simp [f,z])
  change (∑' n : ℕ, f n) = _
  rw [← tsum_subtype_eq_of_support_subset supp]
  apply tsum_congr
  intro n
  change f n.val =
    embed (eval (fun p : S => (n.val.factorization p.val : K)) P) / (b : ℂ)^n.val
  simp [f, Nat.ne_of_gt n.property, div_eq_mul_inv, inv_pow]

theorem valuationRankOfSpecializes (hs : PrimeSet S) (P : I → MvPolynomial S K) {x : K}
    (spec : Specializes (valuationSeries ∘ P) x) :
    (∀ i, HasSum (term (valuationSeries (P i)) (embed x)) (valuationValue (P i) (embed x))) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range
        (fun i => valuationValue (P i) (embed x)))) = (weightRank P : Cardinal) := by
  obtain ⟨_,y,values,rank,_⟩ := spec
  have e : y = fun i => valuationValue (P i) (embed x) := by
    funext i
    exact (values i).tsum_eq.symm.trans (valuationValue_eq_germ (P i) (embed x)).symm
  rw [e,valuationClassRank hs] at rank
  refine ⟨fun i => ?_,rank⟩
  simpa only [Function.comp_apply,e] using values i

/-- §1.1: transcendence degree for the series at a reciprocal integer. -/
theorem valuationRankReciprocal [ExternalInput.Evertse] (hs : PrimeSet S) (b : ℕ) (hb : 2 ≤ b) (P : I → MvPolynomial S K) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      (fun i => reciprocalValue (P i) b))) = (weightRank P : Cardinal) := by
  have spec := (second S hs b hb I (valuationSeries ∘ P) (fun i => valuationSolution hs (P i))).1
  have rank := (valuationRankOfSpecializes hs P spec).2
  rw [show embed (1/(b:K)) = 1/(b:ℂ) by simp] at rank
  exact rank

theorem valuationRankMarked [ExternalInput.Evertse] (hs : PrimeSet S) (P : I → MvPolynomial S K) {x : K} {e : ℕ}
    (mark : printedMark x e) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      (fun i => valuationValue (P i) (embed x)))) = (weightRank P : Cardinal) :=
  (valuationRankOfSpecializes hs P (markedAtPoint x e mark S I (valuationSeries ∘ P)
    (fun i => valuationSolution hs (P i)))).2

theorem valuationFunctionalRank (hs : PrimeSet S) (P : I → MvPolynomial S K) :
    R1.functionalDegree (valuationSeries ∘ P) = (weightRank P : Cardinal) := by
  exact (functional hs (f := valuationSeries ∘ P) (fun i => valuationSolution hs (P i))).trans
    (congrArg Nat.cast (valuationClassRank hs P))

theorem monomialClasses (hs : PrimeSet S) (a : I → S →₀ ℕ) (inj : Function.Injective a)
    (nz : ∀ i, a i ≠ 0) :
    LinearIndependent K (cl ∘ valuationSeries ∘ fun i => monomial (a i) (1 : K)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c zero i
  have eq : valuationClassMap (∑ j, c j • monomial (a j) (1:K)) = 0 := by
    simpa [map_sum,map_smul,valuationClassMap,valuationSeriesLinear] using zero
  have mem := LinearMap.mem_ker.mpr eq
  rw [valuationClassMap_ker hs] at mem
  obtain ⟨d,hd⟩ := mem
  change C d = ∑ j, c j • monomial (a j) (1 : K) at hd
  have read := congrArg (fun P : MvPolynomial S K => P.coeff (a i)) hd
  change (C d).coeff (a i) = (∑ j, c j • monomial (a j) (1 : K)).coeff (a i) at read
  rw [coeff_sum] at read
  have coeff (j : I) : (c j • monomial (a j) (1 : K)).coeff (a i) =
      if i = j then c j else 0 := by simp [coeff_monomial,inj.eq_iff,eq_comm]
  simp only [coeff,Finset.sum_ite_eq,mem_univ,ite_true,coeff_C,ite_eq_right (Ne.symm (nz i))] at read
  exact read.symm

theorem valuationMonomialsReciprocal [ExternalInput.Evertse] (hs : PrimeSet S) (b : ℕ) (hb : 2 ≤ b)
    (a : I → S →₀ ℕ) (inj : Function.Injective a) (nz : ∀ i, a i ≠ 0) :
    AlgebraicIndependent K (fun i => reciprocalValue (monomial (a i) (1 : K)) b) := by
  let P i := monomial (a i) (1 : K)
  obtain ⟨_,y,vals,_,ideal⟩ :=
    (second S hs b hb I (valuationSeries ∘ P) (fun i => valuationSolution hs (P i))).1
  have e : y = fun i => reciprocalValue (P i) b := by
    funext i
    unfold reciprocalValue
    rw [← show embed (1/(b:K)) = 1/(b:ℂ) by simp, valuationValue_eq_germ]
    exact (vals i).tsum_eq.symm
  have li := monomialClasses hs a inj nz
  rw [generatorsTrivial vals li] at ideal
  rw [← e]
  exact algebraicIndependent_iff_ker_eq_bot.mpr ideal

end I4Base.Valuation
