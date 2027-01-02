import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseSeedBoxRows

noncomputable section
namespace I4Base.SeedBox
open ArticleI ArticleI.Manuscript MvPolynomial Finset
open scoped Classical
variable {S : Alphabet} {N : S → ℕ} {m : ℕ} {h : Option Label} {f : Series}

def Regime (S : Alphabet) (h : Option Label) (x : K) :=
  (∃ e, printedMark x e) ∨ S.card ≤ 2 ∨ (h = none ∧ A3)

def rhs (h : Option Label) (N : S → ℕ) (m : ℕ) (i : Grid N × Fin m) :=
  V (index S i.1.val) (basisSeed (Operators.eulerLabel i.2.val h))

theorem rhsConverges (hs : PrimeSet S) (i : Grid N × Fin m) : Converges (rhs h N m i) := by
  have allowed := rhsAllowed hs (Operators.eulerLabel i.2.val h) i.1.val
  apply converges (S := S)
  exact ⟨hs,allowed.1,1,one_ne_zero,by rw [opOne]; exact allowed⟩

theorem rhsValue (hs : PrimeSet S) {x : K} (ha : InDisc x) (i : Grid N × Fin m) :
    ∃ b : K, HasSum (term (rhs h N m i) (embed x)) (embed b) := by
  have conv := rhsConverges (h := h) hs i _ ha.2
  obtain ⟨b,hb⟩ := regularAt (rhsRational hs (Operators.eulerLabel i.2.val h) i.1.val) conv.of_norm.hasSum
  exact ⟨b,(regularSum hb conv.of_norm.hasSum) ▸ conv.of_norm.hasSum⟩

theorem localValue (hs : PrimeSet S) {x : K} (eq : Equation (S := S) h f)
    {b : Grid N × Fin m → K}
    (rhsval : ∀ i, HasSum (term (rhs h N m i) (embed x)) (embed (b i)))
    {y : Grid N × Fin m → ℂ} (vals : Values (jets N f m) x y)
    (a : Grid N) (d : ¬ Outer a) (j : Fin m) :
    y (a,j) = embed (b (a,j)) + ∑ p, embed (jetWeight S j.val p) * y (advance a d p,j) := by
  have right := (rhsval (a,j)).add
    (linearSum (fun p => vals (advance a d p,j)) (jetWeight S j.val))
  have vv := vals (a,j)
  rw [jetRecurrence hs eq a d j] at vv
  apply vv.unique
  have same : term (rhs h N m (a,j) + ∑ p, jetWeight S j.val p • jets N f m (advance a d p,j))
      (embed x) = fun n => term (rhs h N m (a,j)) (embed x) n +
        term (∑ p, jetWeight S j.val p • jets N f m (advance a d p,j)) (embed x) n := by
    funext n
    simp only [term,map_add,add_mul]
  change HasSum (term (rhs h N m (a,j) + ∑ p, jetWeight S j.val p • jets N f m (advance a d p,j))
    (embed x)) _
  rw [same]
  exact right

theorem boundarySpecializes [ExternalInput.Evertse] (hs : PrimeSet S) (eq : Equation (S := S) h f)
    (N : S → ℕ) (m : ℕ) {x : K} (ha : InDisc x) (regime : Regime S h x) :
    Specializes (jets N f m ∘ rimInclusion) x := by
  rcases regime with ⟨e,mark⟩ | size | ⟨imp,a3⟩
  · exact markedAtPoint x e mark S _ _ (fun i => jetSolutions hs eq (rimInclusion i))
  · exact smallAlphabet MixedBaseMahler.twoPrimes S hs size x ha _ _
      (fun i => jetSolutions hs eq (rimInclusion i))
  · subst h
    exact (a3 S hs x ha _ _ (fun i => jetPolynomial hs eq (rimInclusion i))).1

theorem boundaryIndependentValue [ExternalInput.Evertse] (hs : PrimeSet S) (sn : S.Nonempty)
    (eq : Equation (S := S) h f) {x : K} (ha : InDisc x) (regime : Regime S h x)
    {y : Grid N × Fin m → ℂ} (vals : Values (jets N f m) x y) :
    AlgebraicIndependent K (y ∘ rimInclusion) := by
  let I := Rim N × Fin m
  let g : I → Series := jets N f m ∘ rimInclusion
  have li : LinearIndependent K (cl ∘ g) := boundaryClasses hs sn eq N m
  have v : Values g x (y ∘ rimInclusion) := fun i => vals (rimInclusion i)
  have sol (i : I) := jetSolutions hs eq (rimInclusion i)
  rcases regime with ⟨e,mark⟩ | size | ⟨imp,a3⟩
  · exact (atPointIff ha).mp (markedAtPoint x e mark S) I g sol li _ v
  · exact (atPointIff ha).mp (smallAlphabet MixedBaseMahler.twoPrimes S hs size x ha)
      I g sol li _ v
  · subst h
    obtain ⟨U,_,hu,b⟩ := enlarge hs (g := g) (fun i => jetPolynomial hs eq (rimInclusion i))
    exact (sparseIff.mpr a3) U hu x ha I (fun i => profile U 1 (g i))
      (fun i => (b i).1) (symbols hu (fun i => (b i).2) li) _
      (by
        intro i
        change HasSum (term (operateRow hu (profile U 1 (g i)) PowerSeries.X) (embed x)) _
        rw [← (b i).2]
        exact v i)

/-- All the Euler orders before the dilation scaling, with explicit generators
on the interior at each order. -/
theorem jetsAt [ExternalInput.Evertse] (hs : PrimeSet S) (sn : S.Nonempty) (eq : Equation (S := S) h f)
    (N : S → ℕ) (m : ℕ) {x : K} (ha : InDisc x) (regime : Regime S h x) :
    ∃ (y : Grid N × Fin m → ℂ) (b : Grid N × Fin m → K),
      Values (jets N f m) x y ∧
      (∀ i, HasSum (term (rhs h N m i) (embed x)) (embed (b i))) ∧
      AlgebraicIndependent K (y ∘ rimInclusion) ∧
      IntermediateField.adjoin K (Set.range y) = IntermediateField.adjoin K (Set.range (y ∘ rimInclusion)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (boxSize N m : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial (Grid N × Fin m) K →ₐ[K] ℂ).toRingHom =
        jetRows (fun j => jetWeight S j.val) b := by
  let F := jets N f m
  let y (i : Grid N × Fin m) := germ (F i) (embed x)
  have vals : Values F x y :=
    fun i => (converges (jetSolutions hs eq i) _ ha.2).of_norm.hasSum
  have ai := boundaryIndependentValue hs sn eq ha regime vals
  choose b bval using fun i : Grid N × Fin m => rhsValue (h := h) hs ha i
  have result := eliminateJetRows (F := K) (E := ℂ) (fun j => jetWeight S j.val) b y
    (by intro a d j; exact localValue hs eq bval vals a d j) ai
  exact ⟨y,b,vals,bval,ai,result⟩

end I4Base.SeedBox
