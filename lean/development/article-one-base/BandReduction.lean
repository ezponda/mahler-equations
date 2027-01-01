import BandTruncation
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Uniform degree under reduction and simultaneous separation of limiting directions. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial Filter
open scoped Topology

theorem reducedNumeratorDegree {S I : Type} [Fintype I]
    (N : I → MvPolynomial S K) (H : ℕ) (bound : ∀ i, (N i).totalDegree ≤ H)
    (c : I → K) (A G : MvPolynomial S K)
    (eq : G*A = ∑ i, C (c i)*N i) (hG : G ≠ 0) : A.totalDegree ≤ H := by
  by_cases zero : A = 0
  · simp [zero]
  have sumBound : (∑ i, C (c i)*N i).totalDegree ≤ H := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simpa using bound i)
  rw [← eq, totalDegree_mul_of_isDomain hG zero] at sumBound
  omega

/-- After equal limits have been merged, the separated groups are
simultaneously separated on a common tail. -/
theorem separatedDirectionTail {I X : Type} [Finite I] [MetricSpace X]
    (x : ℕ → I → X) (v : I → X)
    (lim : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (v i)))
    (δ : ℝ) (sep : ∀ i j, i ≠ j → δ < dist (v i) (v j)) :
    ∀ᶠ n in atTop, ∀ i j, i ≠ j → δ < dist (x n i) (x n j) := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases e : i = j
  · exact Filter.Eventually.of_forall (fun _ ne => (ne e).elim)
  · exact ((lim i).dist (lim j)).eventually_const_lt (sep i j e) |>.mono
      (fun _ h _ => h)

theorem uniformDirectionTail {I X : Type} [Finite I] [MetricSpace X]
    (x : ℕ → I → X) (v : I → X) (distinct : Function.Injective v)
    (lim : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (v i))) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ i j, i ≠ j → δ < dist (x n i) (x n j) := by
  classical
  letI := Fintype.ofFinite I
  let P := (univ : Finset (I × I)).filter (fun p => p.1 ≠ p.2)
  by_cases occupied : P.Nonempty
  · obtain ⟨p,hp,minimal⟩ := P.exists_min_image (fun p => dist (v p.1) (v p.2)) occupied
    have pos : 0 < dist (v p.1) (v p.2) :=
      dist_pos.mpr (distinct.ne (mem_filter.mp hp).2)
    refine ⟨dist (v p.1) (v p.2)/2, by positivity, ?_⟩
    apply separatedDirectionTail x v lim
    intro i j ne
    exact (half_lt_self pos).trans_le (minimal (i,j) (mem_filter.mpr ⟨mem_univ _,ne⟩))
  · refine ⟨1,zero_lt_one,Filter.Eventually.of_forall (fun n i j ne => ?_)⟩
    exact (occupied ⟨(i,j),mem_filter.mpr ⟨mem_univ _,ne⟩⟩).elim

end ArticleI.Manuscript
