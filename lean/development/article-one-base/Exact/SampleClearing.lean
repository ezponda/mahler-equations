import Exact.IntegerClearing
import Exact.WindowRecovery

/-! Integer clearing is independent of every integral filter chosen at
the same radius. Apply the reconstruction estimate before selecting it. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {J : Type} {S : Alphabet} {g : J → Series}

theorem clearEvaluation (sol : ∀ i, SolutionOn S (g i))
    (rat : ∀ i, rationalCoefficients (g i)) (P : MvPolynomial J ℚ) (k : ℕ) :
    polynomialClearing (aeval g (MvPolynomial.map (algebraMap ℚ K) P)) k := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [map_C,aeval_C]
    change polynomialClearing (PowerSeries.C (algebraMap ℚ K q)) k
    refine ⟨q.den,fun w hw => ⟨q.den,q.den_pos,
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hw _),fun i _ => ?_⟩⟩
    rw [PowerSeries.coeff_C]
    split
    · exact ⟨q.num,by simpa only [map_mul,map_natCast,map_intCast] using congrArg (algebraMap ℚ K) q.den_mul_eq_num⟩
    exact ⟨0,by simp⟩
  | add P Q a b =>
    rw [map_add,map_add]
    exact clearAdd a b
  | mul_X P i a =>
    rw [map_mul,map_mul,map_X,aeval_X]
    exact clearMul a (clearSolution (sol i) (rat i) k)

def integerFilter (W : Polynomial K) :=
  ∀ n : ℕ, ∃ d : ℤ, W.coeff n = d

theorem clearFiltered (sol : ∀ i, SolutionOn S (g i))
    (rat : ∀ i, rationalCoefficients (g i)) (P : MvPolynomial J ℚ) (k : ℕ) :
    ∃ d : ℕ, ∀ w : ℕ, 2 ≤ w → ∃ m : ℕ, 0 < m ∧ m ≤ w^d ∧
      ∀ W, integerFilter W → ∀ i ≤ w^k, ∃ z : ℤ,
        (m:ℂ)*component (filtered g P W) i = z := by
  obtain ⟨d,h⟩ := clearEvaluation sol rat P k
  refine ⟨d,fun w hw => ?_⟩
  obtain ⟨m,pm,bm,e⟩ := h w hw
  refine ⟨m,pm,bm,fun W iw i hi => ?_⟩
  have one : integerThrough (W : Series) 1 (w^k) := by
    intro n _
    rw [Polynomial.coeff_coe,Nat.cast_one,one_mul]
    exact iw n
  obtain ⟨z,eq⟩ := integerMul one e i hi
  rw [one_mul] at eq
  exact ⟨z,by simpa only [component,filtered,map_mul,map_natCast,map_intCast] using congrArg embed eq⟩

structure Sample (g : J → Series) (z : J → ℂ) (P : MvPolynomial J ℚ) (k w : ℕ) where
  x : ℕ
  W : Polynomial K
  A : MvPolynomial J K
  le : w ≤ x
  cap : x ≤ w^k
  integral : integerFilter W
  left : ∀ i, x-w ≤ i → i < x → component (filtered g P W) i = 0
  right : ∀ n ≤ w, component (filtered g P W) (x+n) =
    embed (W.coeff 0)*component (aeval g A) n
  growth : ∀ i : ℕ, ‖component (filtered g P W) (x+(i+(w+1))) -
    embed (W.coeff 0)*component (aeval g A) (i+(w+1))‖ ≤ (w:ℝ)^k*((i:ℝ)+1)^k
  up : ‖embed (W.coeff 0)*aeval z A‖ ≤ (w:ℝ)^k

def Sample.value {z : J → ℂ} {P : MvPolynomial J ℚ} {k w : ℕ} (a : Sample g z P k w) :=
  embed (a.W.coeff 0)*aeval z a.A

def sampleSupply (g : J → Series) (z : J → ℂ) (rays : Set J) :=
  ∀ P : MvPolynomial J ℚ, P ≠ 0 → ¬ (P.vars : Set J) ⊆ rays →
    ∃ k : ℕ, ∀ N : ℕ, ∃ w ≥ N, ∃ (I : Type) (_ : Fintype I)
      (a : I → Sample g z P k w) (c : I → ℂ),
        (∑ i, ‖c i‖) ≤ (w:ℝ)^k ∧ 1 ≤ ‖∑ i, c i*(a i).value‖

theorem windowsOfSamples (sol : ∀ i, SolutionOn S (g i))
    (rat : ∀ i, rationalCoefficients (g i)) {z : J → ℂ} {rays : Set J}
    (make : sampleSupply g z rays) : mixedWindows g z rays := by
  intro P nz mix
  obtain ⟨k,h⟩ := make P nz mix
  obtain ⟨d,clear⟩ := clearFiltered sol rat P k
  refine ⟨d+k,fun N => ?_⟩
  obtain ⟨w,hw,I,inst,a,c,cost,large⟩ := h (N+2)
  have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have wp' : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have p := pow_pos wp k
  obtain ⟨i,lo⟩ := originalSample c (fun i => (a i).value) (inv_pos.mpr p) cost
    (by rw [inv_mul_cancel₀ p.ne'];exact large)
    (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one large))
  obtain ⟨m,pm,bm,cl⟩ := clear w (by omega)
  have one : 1 ≤ (m:ℝ) := by exact_mod_cast pm
  have up : (m:ℝ) ≤ (w:ℝ)^d := by exact_mod_cast bm
  let t := a i
  refine ⟨w,by omega,t.x,m,t.W,t.A,t.le,pm,t.left,fun n hn =>
    cl _ t.integral _ ((Nat.lt_of_lt_of_le hn (Nat.sub_le _ _)).le.trans t.cap),
    t.right,?_,?_,?_⟩
  · intro j
    rw [norm_mul,Complex.norm_natCast,pow_add,mul_assoc]
    exact mul_le_mul up ((t.growth j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (j:ℝ)+1) (Nat.le_add_left k d)) (by positivity))) (norm_nonneg _) (by positivity)
  · rw [mul_assoc,norm_mul,Complex.norm_natCast,pow_add]
    have lb : 1 ≤ (w:ℝ)^k*‖t.value‖ := by rw [mul_comm];exact (inv_le_iff_one_le_mul₀ p).mp lo
    exact lb.trans (mul_le_mul (le_mul_of_one_le_left (by positivity) (one_le_pow₀ wp'))
      (le_mul_of_one_le_left (norm_nonneg _) one) (norm_nonneg _) (by positivity))
  rw [mul_assoc,norm_mul,Complex.norm_natCast,pow_add]
  exact mul_le_mul up t.up (norm_nonneg _) (by positivity)
end ArticleI
