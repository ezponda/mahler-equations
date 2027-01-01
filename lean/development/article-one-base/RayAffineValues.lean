import RayConvergentEvaluation
import Exact.Rational

/-! Rational differences between a companion coordinate and a constant
linear combination of selected coordinates specialize regularly. -/
namespace ArticleI.Manuscript

set_option autoImplicit false
set_option maxHeartbeats 2600000

private theorem rayTerm_sub (f g : Series) (z : ℂ) (n : ℕ) :
    term (f-g) z n = term f z n - term g z n := by simp [term, sub_mul]

theorem raySpecializeAffine {I : Type} [Fintype I] (x : I → Series) (f : Series)
    (α : K) (z : I → ℂ) (y : ℂ) (values : Values x α z) (value : HasSum (term f (embed α)) y)
    (c : I → K) (rationalDifference : f - ∑ i, c i • x i ∈ rational) :
    ∃ a : K, y = embed a + ∑ i, embed (c i) * z i := by
  have lin := linearSum values c
  have sub : HasSum (term (f - ∑ i, c i • x i) (embed α)) (y - ∑ i, embed (c i) * z i) := by
    rw [show term (f - ∑ i, c i • x i) (embed α) =
      (fun n => term f (embed α) n - term (∑ i, c i • x i) (embed α) n) from
      funext fun n => rayTerm_sub _ _ _ n]
    exact value.sub lin
  obtain ⟨a, regular⟩ := regularAt rationalDifference sub
  have eq := regularSum regular sub
  exact ⟨a, sub_eq_iff_eq_add.mp eq⟩

theorem rayAffineValueMemField {I : Type} [Fintype I] (x : I → Series) (f : Series)
    (α : K) (z : I → ℂ) (y : ℂ) (values : Values x α z) (value : HasSum (term f (embed α)) y)
    (c : I → K) (rationalDifference : f - ∑ i, c i • x i ∈ rational) :
    y ∈ IntermediateField.adjoin K (Set.range z) := by
  obtain ⟨a, rfl⟩ := raySpecializeAffine x f α z y values value c rationalDifference
  let E := IntermediateField.adjoin K (Set.range z)
  exact E.add_mem (E.algebraMap_mem a) (E.sum_mem (fun j _ => E.mul_mem
    (E.algebraMap_mem (c j)) (IntermediateField.subset_adjoin K _ (Set.mem_range_self j))))

end ArticleI.Manuscript
