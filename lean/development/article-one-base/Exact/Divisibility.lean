import Exact.SeedRational

/-! The polynomial-vector rationality criterion for an actual scalar equation,
including descent from the alphabet used to expand a hypothetical rational solution. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {S T : Alphabet} {L J : Labels}

theorem expressionInjective (hs : PrimeSet S) :
    Function.Injective (expression S L) := by
  intro A B e
  let labels : ↥L ↪ Option Label := ⟨Subtype.val,Subtype.val_injective⟩
  have g : ∀ i, (A i : RowRing S) - (B i : RowRing S) = 0 := by
    apply primitiveFree hs labels
    intro y
    have u := congrArg (profile S y.val) e
    simp only [expression,map_sum,rowAction hs y.property,basisSeed] at u
    simp only [sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
    exact u
  funext i
  exact MvPolynomial.coe_injective S K (sub_eq_zero.mp (g i))

theorem expressionAction (hs : PrimeSet S) (P : MvPolynomial S K)
    (A : L → MvPolynomial S K) :
    applyOp S P (expression S L A) = expression S L (fun i => P*A i) := by
  obtain ⟨l,e⟩ := opLinear hs P
  rw [← e,expression,expression,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [e,opMul hs _ _ (basisZero _)]

def raiseLabel (g : L ⊆ J) (i : L) : J := ⟨i.val,g i.property⟩

def raiseVector (h : S ⊆ T) (J : Labels) (A : L → MvPolynomial S K) (j : J) :
    MvPolynomial T K := if hj : j.val ∈ L then widen h (A ⟨j.val,hj⟩) else 0

theorem raiseEntry (h : S ⊆ T) (g : L ⊆ J) (A : L → MvPolynomial S K) (i : L) :
    raiseVector h J A (raiseLabel g i) = widen h (A i) := by
  simp [raiseVector,raiseLabel]

theorem raiseExpression (hs : PrimeSet S) (ht : PrimeSet T)
    (h : S ⊆ T) (g : L ⊆ J) (A : L → MvPolynomial S K) :
    expression S L A = expression T J (raiseVector h J A) := by
  apply Fintype.sum_of_injective (raiseLabel g)
  · intro i j e
    exact Subtype.ext (congrArg (fun x : J => x.val) e)
  · intro j hj
    have ne : j.val ∉ L := fun e => hj ⟨⟨j.val,e⟩,rfl⟩
    simp [raiseVector,ne,opZero]
  · intro i
    rw [raiseEntry,widenAction hs ht h _ (basisZero _)]
    rfl

theorem scalarRational (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    {A : L → MvPolynomial S K} {f : Series} (hz : PowerSeries.constantCoeff f = 0)
    (e : applyOp S P f = expression S L A) :
    f ∈ rational ↔ ∀ i, P ∣ A i := by
  constructor
  · intro hr
    have good := maximalPole hs hp hz hr (e.symm ▸ expressionAllowed hs A)
    obtain ⟨D,B,hd,build⟩ := finiteExpression (rationalSeedSpace good)
    let T := S ∪ D
    let J := L ∪ B
    have ht : PrimeSet T := primeUnion hs hd
    have h : S ⊆ T := Finset.subset_union_left
    have g : L ⊆ J := Finset.subset_union_left
    obtain ⟨C,c⟩ := build T J ht Finset.subset_union_right Finset.subset_union_right
    have eq : expression T J (fun i => widen h P * C i) = expression T J (raiseVector h J A) := by
      rw [← expressionAction ht,← c,widenAction hs ht h _ hz,e,← raiseExpression hs ht h g A]
    intro i
    have u := congrFun (expressionInjective ht eq) (raiseLabel g i)
    rw [raiseEntry] at u
    exact (widenDvd h P (A i)).mp ⟨_,u.symm⟩
  · intro div
    choose B b using div
    obtain ⟨z,N,D,g,_⟩ := expressionAllowed hs B
    have eq : f = expression S L B := by
      apply uniqueness hs hp (hz.trans z.symm)
      rw [e,expressionAction hs]
      exact congrArg (expression S L) (funext b)
    rw [eq]
    exact ⟨N,D,g⟩
end ArticleI
