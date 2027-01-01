import ArticleOne.BTail
noncomputable section
namespace I6B
open ArticleI Real
open scoped Classical
variable {S : Alphabet} {M b D T j : ℕ} {δ : ℝ} {z : ℂ}

def massRoot (a : Weight S M b D) (T : ℕ) :=
  Real.sqrt ((M * prodBase S : ℕ) * (a.massBound * (T : ℝ)^D) : ℝ)

def major (a : Weight S M b D) (T j : ℕ) (z : ℂ) : ℝ :=
  Real.sqrt (a.massBound * tailConstant D) +
    ∑ v ∈ cube S T, massRoot a T * 2 *
      (kernel (j*dil v*(M*prodBase S)) z).re

theorem part_sum (a : Weight S M b D) (hs : Bases S) (p : 0 < T)
    {v : S → ℕ} (hv : v ∈ cube S T) (hz : ‖z‖ < 1) (pj : 0 < j) :
    ∃ x : ℂ, HasSum (terms (liftSeq (dil v) (part a v)) (z^j)) x ∧
      Real.sqrt ‖x‖ ≤ massRoot a T * 2 * (kernel (j*dil v*(M*prodBase S)) z).re := by
  have pm : 0 < M * prodBase S := Nat.mul_pos a.indexPos
    (Finset.prod_pos fun i _ => Nat.zero_lt_of_lt (hs.gt i))
  have pd := dil_pos hs v
  have h : ‖(z^j)^dil v‖ < 1 := by
    rw [← pow_mul,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (Nat.mul_pos pj pd).ne'
  obtain ⟨x,s,b⟩ := periodic_sum pm (part a v) (by simp [part]) (part_period a v)
    h (part_bound a hs p hv)
  refine ⟨x,dilate_sum pd _ s,?_⟩
  apply (Real.sqrt_le_sqrt b).trans
  rw [← pow_mul,← pow_mul,← Nat.mul_assoc,Real.sqrt_mul' _ (norm_nonneg _),mul_assoc (massRoot a T)]
  exact mul_le_mul_of_nonneg_left (half_bound (kernel_pos hz (Nat.mul_pos (Nat.mul_pos pj pd) pm)))
    (Real.sqrt_nonneg _)

theorem sqrt_add_norm (a b : ℂ) : Real.sqrt (‖a‖+‖b‖) ≤ Real.sqrt ‖a‖ + Real.sqrt ‖b‖ := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt (norm_nonneg a), Real.sq_sqrt (norm_nonneg b),
                      mul_nonneg (Real.sqrt_nonneg ‖a‖) (Real.sqrt_nonneg ‖b‖)]⟩

theorem sqrt_sum {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    Real.sqrt ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, Real.sqrt ‖f i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Real.sqrt_le_sqrt (norm_add_le _ _)).trans
      ((sqrt_add_norm _ _).trans (add_le_add le_rfl ih))

theorem major_bound (a : Weight S M b D) (hs : Bases S) (p : 0 < T)
    (pd : 0 < δ) (h : 1 ≤ δ^2*(2:ℝ)^T) (hz : ‖z‖ ≤ Real.exp (-δ)) (pj : 0 < j)
    {x : ℂ} (s : HasSum (terms a.seq (z^j)) x) :
    Real.sqrt ‖x‖ ≤ major a T j z := by
  have lt := hz.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr pd))
  have le : ‖z^j‖ ≤ Real.exp (-δ) := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) lt.le pj.ne').trans hz
  obtain ⟨y,sy,by'⟩ := tail_bound a hs pd h le
  choose! f sf bf using fun v hv => part_sum a hs p (v := v) hv lt pj
  have sv : HasSum (terms (cutWeight a T) (z^j)) (∑ v ∈ cube S T, f v) := by
    apply (hasSum_sum sf).congr
    intro n
    simp [terms,cutWeight,Finset.sum_mul]
  have E := (s.sub sv).unique sy
  rw [show x = y + ∑ v ∈ cube S T, f v from sub_eq_iff_eq_add.mp E]
  exact (Real.sqrt_le_sqrt (norm_add_le _ _)).trans
    ((sqrt_add_norm _ _).trans (add_le_add (Real.sqrt_le_sqrt by')
      ((sqrt_sum _ _).trans (Finset.sum_le_sum bf))))
end I6B
