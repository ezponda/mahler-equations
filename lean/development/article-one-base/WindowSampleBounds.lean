import WindowFilterTaylorBounds
import WindowCommonScales

/-! Attach the coefficient windows to the reciprocal sample type,
with a uniform comparison of the two infinite tails. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

private theorem windowTailIndexBound (w x d n : ℕ) (hw : 2 ≤ w)
    (wx : w ≤ x) (xd : x ≤ w^d) :
    ((x+(n+(w+1))+1:ℕ):ℝ) ≤ (w:ℝ)^(d+2)*((n:ℝ)+1) := by
  have b : w ≤ w^d := wx.trans xd
  have b1 : 1 ≤ w^d := (by omega : 1 ≤ w).trans b
  have h : x+(n+(w+1))+1 ≤ 4*w^d*(n+1) := by
    have xw : x+w+2 ≤ 4*w^d := by omega
    have pr := Nat.mul_le_mul_right n (show 1 ≤ 4*w^d by omega)
    rw [Nat.mul_add, mul_one]
    omega
  have cast : ((x+(n+(w+1))+1:ℕ):ℝ) ≤ 4*(w:ℝ)^d*((n:ℝ)+1) := by exact_mod_cast h
  have pow4 : (4:ℝ) ≤ (w:ℝ)^2 :=
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by exact_mod_cast hw) _ |>.trans' (by norm_num)
  exact cast.trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right pow4 (by positivity)).trans_eq (by rw [pow_add,mul_comm])) (by positivity))

/-- Uniform Taylor bounds on the two original series supply the
exact tail exponent required by `Sample`, with no truncation of
either tail beyond the signed window. -/
theorem signedGridSampleOfBounds {S : Alphabet} {I X Y : Type} [Fintype I] {G : ℕ}
    {a : I → S →₀ ℕ} {L ρ δ mesh : ℝ} {F B f k w stride M : ℕ}
    {g : X ⊕ Y → Series} {P₀ : MvPolynomial (X ⊕ Y) ℚ}
    {e : ∀ j, WindowFactorExpansion (g j)} {regular : Finset I}
    (b : SignedSampleGrid a L ρ δ mesh G F B f k w stride M regular e P₀)
    (residue : I → WindowResidue f) (cell : I → Fin k) (z : X ⊕ Y → ℂ)
    (hw : 2 ≤ w) (r : ℕ) :
    let s := taggedSlotSpec (G := G) a δ mesh (fun j => b.grid.u j (residue j) (cell j)) regular
    let x := ∑ j, s.target j
    let A := windowPolarPolynomial (H := windowBoxSize S a L δ mesh) (P := b.filters) e s P₀ (x+w)
    TaylorBound (filtered g P₀ b.W) ((w:ℝ)^r) r →
    TaylorBound (MvPolynomial.aeval g A) ((w:ℝ)^r) r →
    ‖embed (b.W.coeff 0)‖ ≤ (w:ℝ)^r →
    ‖MvPolynomial.aeval z A‖ ≤ (w:ℝ)^r →
    ∃ t : Sample g z P₀ (stride+1+2*r+(stride+2)*r) w, t.x = x ∧ t.W = b.W ∧ t.A = A := by
  intro s x A first second Wcoef Aval
  obtain ⟨le,cap,_,left,right⟩ := b.coefficients residue cell
  let k₀ := stride+1+2*r+(stride+2)*r
  have w1 : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have w2 : 2 ≤ (w:ℝ) := by exact_mod_cast hw
  have left' (i : ℕ) (low : x-w ≤ i) (hi : i < x) :
      component (filtered g P₀ b.W) i = 0 := by
    change embed (PowerSeries.coeff i (filtered g P₀ b.W)) = 0
    rw [left i hi low,map_zero]
  have right' (n : ℕ) (hn : n ≤ w) :
      component (filtered g P₀ b.W) (x+n) =
        embed (b.W.coeff 0)*component (MvPolynomial.aeval g A) n := by
    unfold component
    rw [right n hn,map_mul]
  let t : Sample g z P₀ k₀ w :=
    { x := x, W := b.W, A := A, le := le,
      cap := cap.trans (Nat.pow_le_pow_right (by omega) (by dsimp [k₀]; omega)),
      integral := b.W_integral, left := left', right := right',
      growth := ?_, up := ?_ }
  · exact ⟨t,rfl,rfl,rfl⟩
  · intro j
    let n := x+(j+(w+1))
    let small := j+(w+1)
    have idx := windowTailIndexBound w x stride j hw le cap
    have large : (n:ℝ)+1 ≤ (w:ℝ)^(stride+2)*((j:ℝ)+1) := by
      exact_mod_cast idx
    have smallBound : (small:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast (show small+1 ≤ n+1 by dsimp [n,small]; omega)
    have main : ‖component (filtered g P₀ b.W) n‖ ≤
        (w:ℝ)^(2*r+(stride+2)*r)*((j:ℝ)+1)^r := by
      have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) large r)
        (show 0 ≤ (w:ℝ)^r by positivity)
      refine (first n).trans (u.trans ?_)
      have expand (w : ℝ) : w^(2*r) = w^r*w^r := by rw [two_mul,pow_add]
      rw [mul_pow,← pow_mul,pow_add,expand]
      have h := le_mul_of_one_le_left
        (show 0 ≤ (w:ℝ)^r*((w:ℝ)^((stride+2)*r)*((j:ℝ)+1)^r) by positivity)
        (one_le_pow₀ w1 (n := r))
      exact h.trans_eq (by ring)
    have other : ‖embed (b.W.coeff 0)*component (MvPolynomial.aeval g A) small‖ ≤
        (w:ℝ)^(2*r+(stride+2)*r)*((j:ℝ)+1)^r := by
      rw [norm_mul]
      have h := (second small).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (smallBound.trans large) _) (by positivity))
      refine (mul_le_mul Wcoef h (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [mul_pow,← pow_mul,pow_add,two_mul,pow_add]
      ring
    let E := 2*r+(stride+2)*r
    have q1 : (1:ℝ) ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    change ‖component (filtered g P₀ b.W) n - embed (b.W.coeff 0) *
      component (MvPolynomial.aeval g A) small‖ ≤ _
    refine (norm_sub_le _ _).trans ((add_le_add main other).trans ?_)
    calc
      _ = 2*((w:ℝ)^E*((j:ℝ)+1)^r) := by dsimp [E]; ring
      _ ≤ (w:ℝ)^k₀*((j:ℝ)+1)^k₀ := by
        have pow : (w:ℝ)^(E+1) ≤ (w:ℝ)^k₀ := pow_le_pow_right₀ w1 (by dsimp [E,k₀]; omega)
        rw [← mul_assoc, mul_comm (2:ℝ)]
        have le : (w:ℝ)^E*2 ≤ (w:ℝ)^k₀ := by
          exact (mul_le_mul_of_nonneg_left w2 (by positivity)).trans ((pow_succ _ _).symm.trans_le pow)
        exact mul_le_mul le (pow_le_pow_right₀ q1 (by dsimp [k₀]; omega)) (by positivity) (by positivity)
  · rw [norm_mul]
    exact (mul_le_mul Wcoef Aval (norm_nonneg _) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ w1 (by dsimp [k₀]; omega))

end ArticleI.Manuscript.WindowRawArrays
