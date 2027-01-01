import ArticleOne.I4BaseArticleR4
import ArticleOne.I4BaseJetFunctions
import ArticleOne.I4BaseJoint

noncomputable section
namespace I4Dispersa
open ArticleI ArticleI.Manuscript I4Base Finset MvPolynomial
open scoped Classical

variable {S : Alphabet} {I : Type} [Fintype I]

/-- On a fixed alphabet the arithmetic step only uses the logarithmic gap for that alphabet. -/
theorem symbolValuesOfLogs (hs : PrimeSet S) (logs : LogInput S)
    (x : K) (hx : InDisc x) (B : I → RowRing S) (reg : ∀ i, RegularOperator S (B i))
    (ind : IndependentSymbols B) (y : I → ℂ)
    (v : Values (fun i => operateRow hs (B i) PowerSeries.X) x y) :
    AlgebraicIndependent K y := by
  rcases isEmpty_or_nonempty I with empty | nonempty
  · exact algebraicIndependent_empty_type
  obtain ⟨D,N,one,h⟩ := commonBandDenominator S B reg
  have eq (i : I) : (D : RowRing S) * B i = (N i : RowRing S) := by
    simpa [apply_ite,ite_smul] using h (fun j => if i = j then 1 else 0)
  rw [← impulseValue hs B x y v]
  exact Descent.independent _ (Descent.algValues hs logs D
    ((MvPolynomial.constantCoeff_eq D).symm.trans one) N B eq ind x hx (fun _ => 0))

theorem normalizedValuesOfLogs (hs : PrimeSet S) (logs : LogInput S)
    (x : K) (hx : InDisc x) (g : I → Series) (pure : ∀ i, NormalizedPure S (g i)) :
    Specializes g x := by
  have conv (i : I) := converges (solution (purePolynomial hs (pure i)))
  let y := fun i => ∑' n, term (g i) (embed x) n
  have v : Values g x y := fun i => (conv i _ hx.2).of_norm.hasSum
  let B := fun i => profile S 1 (g i)
  have s (i : I) : RegularOperator S (B i) ∧ g i = operateRow hs (B i) PowerSeries.X := by
    obtain ⟨z,D,N,d,e⟩ := pure i
    have nz : D ≠ 0 := fun h => d (by simp [h])
    exact singleSeed hs z nz e
  obtain ⟨M,a,inj,span,li⟩ := exists_linearIndependent' K (cl ∘ g)
  let : Fintype M := Fintype.ofInjective a inj
  have ai : AlgebraicIndependent K (y ∘ a) := by
    apply symbolValuesOfLogs hs logs x hx (B ∘ a) (fun j => (s _).1)
      (symbols (f := g ∘ a) hs (fun j => (s _).2) li)
    intro j
    dsimp only [Function.comp_apply]
    rw [← (s (a j)).2]
    exact v _
  refine ⟨conv,y,v,?_,?_⟩
  · rw [fieldReduction v a span,independentDegree ai,classRank,← span,finrank_span_eq_card li]
  · exact kernelViaSublist _ y a ai (killsGenerators v) (basisReduction v a span)

set_option maxHeartbeats 1300000 in
/-- Boundary of a Pascal box, for the actual list of dilated derivative germs. -/
theorem boxJetValuesOfLogs (hs : PrimeSet S) (logs : LogInput S) (sn : S.Nonempty)
    {f : Series} (hf : PascalOn (S := S) univ f) (N : S → ℕ) (m : ℕ) (x : K) (hx : InDisc x) :
    AlgebraicIndependent K (ordinary (m := m) N f x ∘ includeRim) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (ordinary (m := m) N f x))) =
      (boxSize N m : Cardinal) := by
  have p (i : Grid N × Fin m) : NormalizedPure S (fullW N f m i) :=
    weightedPure hs hf i.1 i.2.val m
  obtain ⟨_,y,v,r,_⟩ := normalizedValuesOfLogs hs logs x hx (fullW (m := m) N f m) p
  let c (i : Grid N × Fin m) := (x ^ i.2.val)⁻¹
  have nz (i) : c i ≠ 0 := inv_ne_zero (pow_ne_zero _ hx.1)
  have e : ∀ i, ordinary N f x i = algebraMap K ℂ (c i) * y i := ordinary_eq hs hf hx v
  constructor
  · have a : AlgebraicIndependent K (y ∘ includeRim) := by
      obtain ⟨_,u,w,_,eq⟩ := normalizedValuesOfLogs hs logs x hx (rimW (m := m) N f m)
        (fun i => p (includeRim i))
      have uy : u = y ∘ includeRim := by
        funext i
        have wi := w i
        change HasSum (term (fullW N f m (includeRim i)) (embed x)) (u i) at wi
        exact wi.unique (v (includeRim i))
      rw [← uy]
      rw [generatorsTrivial w (rimWeightedIndependent hs sn hf N m m)] at eq
      exact algebraicIndependent_iff_ker_eq_bot.mpr eq
    exact scaleIndependent (c ∘ includeRim) (fun i => nz _) (fun i => e (includeRim i)) a
  · rw [scaleField c nz e,r,weightedRank hs sn hf]

end I4Dispersa
