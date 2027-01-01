import ArticleOne.I4ContactoProper
open ArticleI MvPolynomial Finset Real Submodule
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

theorem splitSample (hs : PrimeSet S) (x : S) (D : MvPolynomial S K)
    (N : I → L → MvPolynomial S K) (sec : X x ∣ 1-D)
    (least : ∀ B, (∀ i j, D ∣ B*N i j) → D ∣ B)
    (f : I → Series) (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S D (f i) = expression S L (N i))
    (li : LinearIndependent K (cl ∘ f))
    (bad : ¬ ∀ b ∈ D.support, logWeight hs x (log x.val) b ≤ 0) :
    ∃ (a b : ℕ) (y : Fin a → Series) (v : Fin (b+1) → Series),
      a < Fintype.card I ∧ span K (Set.range (Sum.elim y v)) = span K (Set.range f) ∧
      LinearIndependent K (Sum.elim y v) ∧ slopeSample x.val y v := by
  obtain ⟨u,r,px,slope,wu,mem,cone⟩ := topRay hs x D sec bad
  obtain ⟨a,b,y,v,lt,ys,vf,sp,ind⟩ := splitSpace _ (properRows hs x D N sec least u r px wu mem cone)
  let M := Fintype.linearCombination K f
  have k : M.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro w e
    exact funext (Fintype.linearIndependent_iff.mp (li.of_comp cl) w e)
  have g : Sum.elim (M ∘ y) (M ∘ v) = M ∘ Sum.elim y v := by
    funext j
    cases j <;> rfl
  refine ⟨a,b,M ∘ y,M ∘ v,lt,?_,by rw [g];exact ind.map' M k,?_⟩
  · rw [g,Set.range_comp,← Submodule.map_span,sp,Submodule.map_top]
    exact Fintype.range_linearCombination K f
  have zero (w) : PowerSeries.constantCoeff (M w) = 0 := by
    simp [M,Fintype.linearCombination_apply,map_sum,z]
  have combo (w) : applyOp S D (M w) = expression S L (fun j => Blend N j w) := by
    obtain ⟨l,h⟩ := opLinear hs D
    rw [← h]
    unfold M; rw [Fintype.linearCombination_apply,map_sum]; simp only [map_smul]; simp only [h,eq]
    exact combinedExpression hs N w
  obtain ⟨B,s,h⟩ := collectSlow x _ D N y ys
  choose Q q using h
  have nd := support_nonempty.mp (show D.support.Nonempty from ⟨u,mem⟩)
  have slowEq (i) : applyOp S B ((M ∘ y) i) = expression S L (Q i) := by
    apply uniqueness hs nd ((opNormalized B (zero (y i))).trans (expressionAllowed hs _).1.symm)
    rw [← opMul hs _ _ (zero (y i)),mul_comm D B,opMul hs _ _ (zero (y i)),combo,
      expressionAction hs,expressionAction hs]
    exact congrArg (expression S L) (funext (q i))
  obtain ⟨w,t,pw,pt,tr,wt,ct⟩ := slowRay hs x B slope s
  obtain ⟨V,hv⟩ := s.1
  have eb : 1-X x*V = B := by rw [← hv,sub_sub_cancel]
  have slow := sectionGrowth hs x w t pt wt pw V Q (M ∘ y) (fun i => zero _) (by rw [eb];exact slowEq)
    (by rw [eb];exact ct)
  obtain ⟨U,hu⟩ := sec
  have ed : 1-X x*U = D := by rw [← hu,sub_sub_cancel]
  let R := fun i j => Blend N j (v i)
  have E (i) : applyOp S (1-X x*U) ((M ∘ v) i) = expression S L (R i) := by
    rw [ed]; exact combo _
  rw [← ed] at cone
  have fast : FastList x (logWeight hs x r) (1-X x*U) R := by
    rw [ed]
    intro c nc P p d
    apply vf c nc
    refine ⟨P,p,?_⟩
    intro j
    rw [map_sum]
    simp only [map_smul]
    exact d j
  have pr : 0 < r := pt.trans tr
  have quick := sectionGrowth hs x u r pr wu px U R (M ∘ v) (fun i => zero _) E cone
  exact sampleFromUpper hs x u r slope wu px U R _ (fun i => zero _) E cone fast _
    (growthUpper hs x u wu px tr quick slow)
