import ArticleOne.BCramer
noncomputable section
namespace I6B
open ArticleI Matrix
open scoped Classical
variable {S : Alphabet} {M b D H : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

def sampled (e : S → ℕ) (H : ℕ) (a : Weight S M b D) :=
  ∀ x : Sample M b D e, smallInt H (x.diff a.seq)

theorem common_denominator (v : I → Weight S M b D)
    (hs : Bases S) (norm : Normal S M e) (hm : 0 < M) (hb : 0 < b)
    (li : Independent (fun i => (v i).seq)) (h : ∀ i, sampled e H (v i)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ height (Fintype.card I) H ∧
      ∀ a : Weight S M b D, sampled e H a → ∀ A : I → K,
        HasPeriod M (fun n => a.seq n - ∑ i, A i * (v i).seq n) →
        ∀ j, smallInt (height (Fintype.card I) H) ((d : K) * A j) := by
  obtain ⟨r,det⟩ := square_minor _ (sample_independent v hs norm hm hb li)
  let B : Matrix I I K := Matrix.of fun i j => (r i).diff (v j).seq
  obtain ⟨z,nz,le,E⟩ := clear_matrix B H (fun i j => h j (r i)) det
  refine ⟨z.natAbs,Int.natAbs_pos.mpr nz,le,?_⟩
  intro a ha A p j
  have bnd : ∀ i, smallInt H (B.mulVec A i) := by
    intro i
    have eq : B.mulVec A i = (r i).diff a.seq := by
      have W := p _ _ (r i).hn (r i).hm (r i).same
      simp only [Matrix.mulVec,dotProduct,B,Matrix.of_apply,Sample.diff,sub_mul,Finset.sum_sub_distrib]
      simp only [mul_comm (A _)] at W
      linear_combination -W
    rw [eq]
    exact ha _
  obtain ⟨w,hw,bw⟩ := E A bnd j
  rcases le_total 0 z with pos | neg
  · refine ⟨w,?_,bw⟩
    rw [hw,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg pos]
  refine ⟨-w,?_,by simpa using bw⟩
  rw [Int.cast_neg,hw,← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos neg,Int.cast_neg,neg_mul]
end I6B
