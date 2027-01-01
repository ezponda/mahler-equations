import ArticleOne.I4ContactoCommon
open ArticleI MvPolynomial Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι Y : Type} [Fintype ι]

def Growth (p : ℕ) (r : ℝ) (f : ι → Series) :=
  ∃ c : ℕ, ∀ n (g : Rot p), g^(p^n) = 1 →
    ∃ (s : ℕ) (D : Series), (s:ℝ) ≤ c * exp r ^ n ∧ clearsAt g f s D

theorem sectionGrowth (hs : PrimeSet S) (x : S) (u : Expn S) (r : ℝ)
    (pr : 0 < r) (wu : logWeight hs x r u = 0) (px : 0 < u x)
    (U : MvPolynomial S K) (N : ι → L → MvPolynomial S K) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (1-X x*U) (f i) = expression S L (N i))
    (cone : ∀ b ∈ (1-X x*U).support, logWeight hs x r b ≤ 0) :
    Growth x.val r f := by
  obtain ⟨A,C,pa,pc,all⟩ := supportCone x U _ N rfl (by rw [sub_sub_cancel]; exact dvd_mul_right _ _)
    (logWeight hs x r) cone (logInject hs x r) u wu
  obtain ⟨B,mass⟩ := layerMass hs x u r A C pr pa pc px
  obtain ⟨c,bd⟩ := commonExpression (ι := ι) hs L
  refine ⟨c*B,?_⟩
  intro n g ge
  let T := fun i => packet x U n (N i)
  let t := univ.biUnion (fun i => univ.biUnion (fun j => (T i j).support))
  have sub (i : ι) (j : L) : (T i j).support ⊆ t :=
    fun _ h => mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨j,mem_univ _,h⟩⟩
  obtain ⟨D,d⟩ := bd t T sub g
  refine ⟨c * ∑ b ∈ t, index S b,D,?_,d.1,d.2.1,?_⟩
  · have m := mass n t (by
      intro b hb
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hb
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      have a := all n i j b hj
      refine ⟨?_,a.1,a.2⟩
      have e := mem_support_iff.mp hj
      unfold T packet at e
      rw [cutCoeff] at e
      exact by_contradiction fun v => e (ite_eq_right v))
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left m (by positivity)
  intro i
  have inc : increment (f i) g = increment (expression S L (T i)) g := by
    refine (incrementFormula hs x U (z i) _ g ge).trans ?_
    rw [eq i,expressionAction hs,expression,expression]
    simp only [increment,map_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => cutIncrement hs x _ _ g ge _
  rw [inc]
  exact d.2.2 i
