import ArticleOne.BMajorant
noncomputable section
namespace I6B
open ArticleI Real MeasureTheory
open scoped Classical
variable {S : Alphabet} {M b D T j : ℕ} {R : ℝ}

theorem major_mean (a : Weight S M b D) (hs : Bases S) (pj : 0 < j)
    (p : 0 ≤ R) (h : R < 1) :
    CircleIntegrable (major a T j) 0 R ∧
    circleAverage (major a T j) 0 R =
      Real.sqrt (a.massBound * tailConstant D) + (cube S T).card * (massRoot a T * 2) := by
  let f := fun v : S → ℕ => fun z : ℂ => (kernel (j*dil v*(M*prodBase S)) z).re
  let c := massRoot a T * 2
  let y := Real.sqrt (a.massBound * tailConstant D)
  have E : major a T j = (fun _ => y) + ∑ v ∈ cube S T, c • f v := by
    funext z; simp [major,c,y,f]
  have pos (v : S → ℕ) : 0 < j*dil v*(M*prodBase S) :=
    Nat.mul_pos (Nat.mul_pos pj (dil_pos hs v)) (Nat.mul_pos a.indexPos
      (Finset.prod_pos fun i _ => Nat.zero_lt_of_lt (hs.gt i)))
  have ci (v : S → ℕ) (_ : v ∈ cube S T) : CircleIntegrable (c • f v) 0 R := by
    apply CircleIntegrable.const_smul
    apply ContinuousOn.circleIntegrable p
    intro z hz
    rw [Metric.mem_sphere,dist_zero_right] at hz
    exact (Complex.continuous_re.continuousAt.comp
      (kernel_diff (hz.trans_lt h) (pos v)).continuousAt).continuousWithinAt
  have E1 (v : S → ℕ) : circleAverage (c • f v) 0 R = c := by
    rw [circleAverage_smul,show circleAverage (f v) 0 R = 1 from (kernel_mean p h (pos v)).2]
    simp
  rw [E]
  have sum := CircleIntegrable.sum _ ci
  refine ⟨(circleIntegrable_const y _ _).add sum,?_⟩
  rw [circleAverage_add (circleIntegrable_const _ _ _) sum,circleAverage_const,circleAverage_sum ci]
  simp only [E1,Finset.sum_const,nsmul_eq_mul,c,y]
end I6B
