import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Exact.FunctionalRank

/-! Convex support of a product, as used in Proposition 16.1. -/
noncomputable section
namespace ArticleI.ConvexSupport
open MvPolynomial Finset
open scoped Classical
variable {σ F : Type} [Field F]

theorem maximumProduct (w : σ → ℝ) (P Q : MvPolynomial σ F) (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∃ c ∈ (P * Q).support, ∀ a ∈ P.support, ∀ b ∈ Q.support,
      Finsupp.weight w a + Finsupp.weight w b ≤ Finsupp.weight w c := by
  obtain ⟨a,ha,ma⟩ := exists_max_image P.support (Finsupp.weight w)
    (support_nonempty.mpr hp)
  obtain ⟨b,hb,mb⟩ := exists_max_image Q.support (Finsupp.weight w)
    (support_nonempty.mpr hq)
  let A := Finsupp.weight w a
  let B := Finsupp.weight w b
  let topP := weightedHomogeneousComponent w A P
  let topQ := weightedHomogeneousComponent w B Q
  have ap : topP ≠ 0 := by
    intro z
    have := congrArg (fun R : MvPolynomial σ F => R.coeff a) z
    simp [topP,A,coeff_weightedHomogeneousComponent,mem_support_iff.mp ha] at this
  have bq : topQ ≠ 0 := by
    intro z
    have := congrArg (fun R : MvPolynomial σ F => R.coeff b) z
    simp [topQ,B,coeff_weightedHomogeneousComponent,mem_support_iff.mp hb] at this
  obtain ⟨c,hc⟩ := support_nonempty.mpr (mul_ne_zero ap bq)
  have wt : Finsupp.weight w c = A+B :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous A P).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous B Q)) (mem_support_iff.mp hc)
  have eq : (topP * topQ).coeff c = (P * Q).coeff c := by
    rw [coeff_mul,coeff_mul]
    apply sum_congr rfl
    intro ij hij
    by_cases pi : P.coeff ij.1 = 0
    · simp [topP,coeff_weightedHomogeneousComponent,pi]
    by_cases qj : Q.coeff ij.2 = 0
    · simp [topQ,coeff_weightedHomogeneousComponent,qj]
    have hi := ma ij.1 (mem_support_iff.mpr pi)
    have hj := mb ij.2 (mem_support_iff.mpr qj)
    have add := congrArg (Finsupp.weight w) (mem_antidiagonal.mp hij)
    rw [map_add,wt] at add
    have ei : Finsupp.weight w ij.1 = A := by dsimp [A,B] at *; linarith
    have ej : Finsupp.weight w ij.2 = B := by dsimp [A,B] at *; linarith
    simp [topP,topQ,coeff_weightedHomogeneousComponent,ei,ej]
  exact ⟨c,mem_support_iff.mpr (eq ▸ (mem_support_iff.mp hc)),
    fun i hi j hj => wt.symm ▸ add_le_add (ma _ hi) (mb _ hj)⟩

def realIndex (a : σ →₀ ℕ) : σ → ℝ := fun i => a i

theorem translateInside [Fintype σ] (P Q : MvPolynomial σ F) (C : Finset (σ →₀ ℕ))
    (cover : (P*Q).support ⊆ C)
    (convexLattice : ∀ a, realIndex a ∈ convexHull ℝ (realIndex '' (C : Set (σ →₀ ℕ))) → a ∈ C)
    {a b : σ →₀ ℕ} (ha : a ∈ P.support) (hb : b ∈ Q.support) : a+b ∈ C := by
  classical
  by_contra outside
  have fin : (realIndex '' (C : Set (σ →₀ ℕ))).Finite := C.finite_toSet.image _
  obtain ⟨f,t,sep,large⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (fin.isClosed_convexHull (𝕜 := ℝ))
    (fun h => outside (convexLattice (a+b) h))
  let w (i : σ) : ℝ := f (Pi.single i (1:ℝ))
  have eval (d : σ →₀ ℕ) : Finsupp.weight w d = f (realIndex d) := by
    have expand : realIndex d = ∑ i, d i • Pi.single i (1:ℝ) := by
      ext i
      simp [realIndex,Finset.sum_apply,Pi.single_apply,nsmul_eq_mul]
    rw [expand,map_sum,Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    apply Finset.sum_congr rfl
    intro i _
    change d i • f (Pi.single i (1:ℝ)) = f (d i • Pi.single i (1:ℝ))
    rw [map_nsmul]
  obtain ⟨c,hc,high⟩ := maximumProduct w P Q
    (support_nonempty.mp ⟨a,ha⟩) (support_nonempty.mp ⟨b,hb⟩)
  have sm : realIndex (a+b) = realIndex a + realIndex b := by
    ext i
    simp [realIndex]
  have lt := sep (realIndex c) (subset_convexHull ℝ _ ⟨c,cover hc,rfl⟩)
  have bound := high a ha b hb
  rw [eval,eval,eval] at bound
  rw [sm,map_add] at large
  linarith
end ArticleI.ConvexSupport
