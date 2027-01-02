import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I6bA2Marked

namespace I6bA2
open ArticleI I4Descenso
open scoped ComplexConjugate
noncomputable section

/-- Real Pisot numbers, allowing degree one. -/
def IsPisot (θ : ℝ) : Prop :=
  1 < θ ∧ IsIntegral ℤ θ ∧
    ∀ z : ℂ, IsConjRoot ℚ (θ : ℂ) z → z ≠ (θ : ℂ) → ‖z‖ < 1

/-- Real Salem numbers. At least one conjugate lies on the unit circle. -/
def IsSalem (θ : ℝ) : Prop :=
  1 < θ ∧ IsIntegral ℤ θ ∧
    (∀ z : ℂ, IsConjRoot ℚ (θ : ℂ) z → z ≠ (θ : ℂ) → ‖z‖ ≤ 1) ∧
    ∃ z : ℂ, IsConjRoot ℚ (θ : ℂ) z ∧ ‖z‖ = 1

private theorem complexIntegral {θ : ℝ} (h : IsIntegral ℤ θ) :
    IsIntegral ℤ (θ : ℂ) :=
  (Mark.integralAtInclusion Complex.ofRealHom θ).mpr h

/-- A root of the reciprocal of β is marked with the same exponent as
its root equation. All solutions of the root equation are included. -/
theorem ofReciprocalRoot {a : K} {n : ℕ} (hn : 0 < n) {β : ℂ} (βlarge : 1 < ‖β‖)
    (integral : IsIntegral ℤ β)
    (conjugates : ∀ z : ℂ, IsConjRoot ℚ β z → z ≠ β → z ≠ conj β → ‖z‖ ≤ 1)
    (root : (embed a)^n = β⁻¹) : InDisc a ∧ PowerCondition a n := by
  have bn : β ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans βlarge).ne'
  have nz : a ≠ 0 := by
    intro za
    rw [za,map_zero,zero_pow hn.ne'] at root
    exact (inv_ne_zero bn) root.symm
  have np : ‖embed a‖^n < 1 := by
    rw [← norm_pow,root,norm_inv]
    exact inv_lt_one_of_one_lt₀ βlarge
  have lt : ‖embed a‖ < 1 := by
    by_contra! h
    exact np.not_ge (one_le_pow₀ h)
  have read : reciprocalPower a n = β := by
    rw [reciprocalPower,inv_pow,root,inv_inv]
  exact ⟨⟨nz,lt⟩,hn,read.symm ▸ integral,read.symm ▸ conjugates⟩

/-- Every nth root of a marked point is marked with exponent n * e. -/
theorem rootOfMarked {a b : K} {n e : ℕ} (hn : 0 < n) (ha : InDisc a)
    (mark : PowerCondition a e) (root : (embed b)^n = embed a) :
    InDisc b ∧ PowerCondition b (n*e) := by
  have nz : b ≠ 0 := by
    intro zb
    rw [zb,map_zero,zero_pow hn.ne'] at root
    exact ((map_ne_zero embed).mpr ha.1) root.symm
  have np : ‖embed b‖^n < 1 := by rw [← norm_pow,root]; exact ha.2
  have lt : ‖embed b‖ < 1 := by
    by_contra! h
    exact np.not_ge (one_le_pow₀ h)
  have read : reciprocalPower b (n*e) = reciprocalPower a e := by
    rw [reciprocalPower,reciprocalPower,pow_mul,inv_pow,root]
  exact ⟨⟨nz,lt⟩,Nat.mul_pos hn mark.1,read.symm ▸ mark.2⟩

private theorem ofRealReciprocalRoot {θ : ℝ} (big : 1 < θ) (int : IsIntegral ℤ θ)
    (conjugates : ∀ z : ℂ, IsConjRoot ℚ (θ : ℂ) z → z ≠ (θ : ℂ) → ‖z‖ ≤ 1)
    {a : K} {n : ℕ} (hn : 0 < n) (root : (embed a)^n = (θ : ℂ)⁻¹) :
    InDisc a ∧ PowerCondition a n := by
  apply ofReciprocalRoot hn _ (complexIntegral int) (fun z hz hne _ => conjugates z hz hne) root
  rwa [Complex.norm_real,Real.norm_of_nonneg (zero_lt_one.trans big).le]

theorem pisotRootMark {θ : ℝ} (h : IsPisot θ) {a : K} {n : ℕ} (hn : 0 < n)
    (root : (embed a)^n = (θ : ℂ)⁻¹) : InDisc a ∧ PowerCondition a n :=
  ofRealReciprocalRoot h.1 h.2.1 (fun z hz hnz => (h.2.2 z hz hnz).le) hn root

theorem salemRootMark {θ : ℝ} (h : IsSalem θ) {a : K} {n : ℕ} (hn : 0 < n)
    (root : (embed a)^n = (θ : ℂ)⁻¹) : InDisc a ∧ PowerCondition a n :=
  ofRealReciprocalRoot h.1 h.2.1 h.2.2.1 hn root

def realIntegralInK (θ : ℝ) (h : IsIntegral ℤ θ) : K :=
  ⟨(θ : ℂ),(mem_algebraicClosure_iff' (F := ℚ)).mpr
    ((complexIntegral h).tower_top (A := ℚ))⟩

/-- The roots quantified by the specialization theorems exist in K. -/
theorem existsReciprocalRoot {θ : ℝ} (int : IsIntegral ℤ θ) {n : ℕ} (hn : 0 < n) :
    ∃ a : K, (embed a)^n = (θ : ℂ)⁻¹ := by
  let _ : IsAlgClosed K :=
    (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp
      (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (realIntegralInK θ int)⁻¹ hn
  refine ⟨a,?_⟩
  have eq := congrArg embed ha
  rwa [map_pow,map_inv₀] at eq

variable {I : Type} [Fintype I] (f : I → Series)

theorem atPisotRoot [ExternalInput.Evertse] {θ : ℝ} (h : IsPisot θ) {a : K} {n : ℕ} (hn : 0 < n)
    (root : (embed a)^n = (θ : ℂ)⁻¹) (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    I4Base.Conclusion f a :=
  let mark := pisotRootMark h hn root
  atPowerCondition f mark.1 mark.2 sol

theorem atSalemRoot [ExternalInput.Evertse] {θ : ℝ} (h : IsSalem θ) {a : K} {n : ℕ} (hn : 0 < n)
    (root : (embed a)^n = (θ : ℂ)⁻¹) (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    I4Base.Conclusion f a :=
  let mark := salemRootMark h hn root
  atPowerCondition f mark.1 mark.2 sol

theorem atPisotReciprocal [ExternalInput.Evertse] {θ : ℝ} (h : IsPisot θ) (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    I4Base.Conclusion f (realIntegralInK θ h.2.1)⁻¹ :=
  atPisotRoot f h Nat.one_pos (by rw [pow_one,map_inv₀]; rfl) sol

theorem atSalemReciprocal [ExternalInput.Evertse] {θ : ℝ} (h : IsSalem θ) (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    I4Base.Conclusion f (realIntegralInK θ h.2.1)⁻¹ :=
  atSalemRoot f h Nat.one_pos (by rw [pow_one,map_inv₀]; rfl) sol

theorem integerRootMark {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n)
    {a : K} (root : (embed a)^n = (b : ℂ)⁻¹) : InDisc a ∧ PowerCondition a n := by
  apply ofReciprocalRoot hn _ (isIntegral_natCast (R := ℤ) b) _ root
  · rw [Complex.norm_natCast]
    exact_mod_cast (show 1 < b by omega)
  · intro z hz hne _
    have hz' : IsConjRoot ℚ (algebraMap ℚ ℂ (b : ℚ)) z := by simpa using hz
    exact (hne (by simpa using hz'.eq_algebraMap)).elim

theorem atIntegerReciprocal [ExternalInput.Evertse] {b : ℕ} (hb : 2 ≤ b) (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    I4Base.Conclusion f (1 / (b : K)) := by
  have mark := integerRootMark hb Nat.one_pos (a := 1 / (b : K)) (by simp [one_div])
  exact atPowerCondition f mark.1 mark.2 sol

private theorem sqrtTwoInverseSquare : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^2 = (2:ℂ)⁻¹ := by
  rw [Complex.ofReal_inv,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

private theorem sqrtTwoInverseAlgebraic : IsAlgebraic ℚ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [sqrtTwoInverseSquare]
  simpa using (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) ((2 : ℚ)⁻¹))

def sqrtTwoReciprocal : K :=
  ⟨_,(mem_algebraicClosure_iff' (F := ℚ)).mpr sqrtTwoInverseAlgebraic.isIntegral⟩

theorem embed_sqrtTwoReciprocal : embed sqrtTwoReciprocal = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := rfl

theorem sqrtTwoReciprocalMark : InDisc sqrtTwoReciprocal ∧ PowerCondition sqrtTwoReciprocal 2 :=
  integerRootMark (by decide : 2 ≤ (2:ℕ)) (by decide : 0 < (2:ℕ))
    (by simpa only [embed_sqrtTwoReciprocal,Nat.cast_ofNat] using sqrtTwoInverseSquare)

theorem atSqrtTwoReciprocal [ExternalInput.Evertse] (sol : ∀ i, ∃ S, SolutionOn S (f i)) :
    I4Base.Conclusion f sqrtTwoReciprocal :=
  atPowerCondition f sqrtTwoReciprocalMark.1 sqrtTwoReciprocalMark.2 sol

end
end I6bA2
