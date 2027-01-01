import AtomBandFamily
import Exact.IntegerClearing

/-! Common clearing and size bounds for the actual rational operator rows. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset
variable {S : Alphabet}

/-- The impulse at Taylor index one reads the inverse row at every
smooth index. -/
theorem impulseOperator_read (hs : PrimeSet S) (B : RowRing S) (a : S →₀ ℕ) :
    PowerSeries.coeff (index S a) (operateRow hs B PowerSeries.X) =
      MvPowerSeries.coeff a B := by
  have one : PrimitiveIndex S 1 := ⟨by decide,fun p => (hs p p.property).not_dvd_one⟩
  have px : profile S 1 (PowerSeries.X : Series) = 1 := by
    ext b
    rw [profileCoeff,mul_one,PowerSeries.coeff_X,MvPowerSeries.coeff_one]
    have hb : index S b = 1 ↔ b = 0 := by
      have ez : index S (0 : S →₀ ℕ) = 1 := by simp [index]
      rw [← ez]
      exact (indexInj hs).eq_iff
    by_cases h : b = 0
    · simp [h,index]
    · simp [h,hb]
  have e := operateRow_profile hs B (PowerSeries.X : Series) one
  rw [px,mul_one] at e
  have h := congrArg (MvPowerSeries.coeff a) e
  rwa [profileCoeff,mul_one] at h

/-- Polynomial magnitude up to a power of the window scale, from the
existing logarithmic coefficient-growth theorem. -/
theorem windowArchimedeanCost {f : Series} (good : LogGrowth f) (j : ℕ) :
    ∃ k : ℕ, ∀ w : ℕ, 2 ≤ w → ∀ n ≤ w^j,
      ‖embed (PowerSeries.coeff n f)‖ ≤ (w:ℝ)^k := by
  obtain ⟨A,r,cert⟩ := good
  obtain ⟨C,cC,bound⟩ := weightEstimates A
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨d*r*(j+1)*2,fun w hw n hn => ?_⟩
  let t := Nat.log 2 w
  have tp : 0 < t := Nat.log_pos (by decide : 1 < 2) hw
  have wup : w^j < 2^((t+1)*(j+1)) := by
    rw [pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : w > 0) (Nat.le_succ j))
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) w) (Nat.succ_ne_zero j))
  have p := bound _ _ (cert _ n (hn.trans_lt wup))
  have exponent : d*(r*((t+1)*(j+1))) ≤ t*(d*r*(j+1)*2) := by
    have cap : t+1 ≤ t*2 := by omega
    calc
      _ ≤ d*(r*((t*2)*(j+1))) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ C^(r*((t+1)*(j+1))) := p.1
    _ ≤ ((2:ℝ)^d)^(r*((t+1)*(j+1))) := pow_le_pow_left₀ (by linarith) hd.le _
    _ ≤ (2:ℝ)^(t*(d*r*(j+1)*2)) := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) exponent
    _ = ((2:ℝ)^t)^(d*r*(j+1)*2) := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (show w ≠ 0 by omega)) _

/-- All translated inverse rows share one integer clearing the prefix,
along with a polynomial magnitude bound. The shift vectors and the
number of rows can vary after that integer has been selected. -/
theorem atomBandRowCosts (hs : PrimeSet S) (Q : MvPolynomial S ℚ)
    (unit : MvPolynomial.constantCoeff (rationalOp Q) = 1) (j : ℕ) :
    ∃ k : ℕ, ∀ w : ℕ, 2 ≤ w → ∃ m : ℕ, 0 < m ∧ m ≤ w^k ∧
      ∀ (B : RowRing S) (a b : S →₀ ℕ),
      (rationalOp Q : RowRing S)*B = (rayMonomial S b : MvPolynomial S K) →
      index S a ≤ w^j →
      ‖embed (MvPowerSeries.coeff a B)‖ ≤ (w:ℝ)^k ∧
        ∃ c : ℤ, (m:K)*MvPowerSeries.coeff a B = c := by
  have inv : IsUnit (rationalOp Q : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq,unit]
    exact isUnit_one
  obtain ⟨u,hu⟩ := inv
  let U : RowRing S := ↑u⁻¹
  let f := operateRow hs U PowerSeries.X
  have eq : applyOp S (rationalOp Q) f = PowerSeries.X := by
    change applyOp S (rationalOp Q) (operateRow hs U PowerSeries.X) = _
    rw [operateRow_polynomial_mul,← hu,show (↑u : RowRing S)*U = 1 from u.mul_inv]
    have a := operateRow_polynomial hs (1 : MvPolynomial S K) (f := PowerSeries.X) (by simp)
    rw [MvPolynomial.coe_one] at a
    exact a.trans (by simp [applyOp,index,Vone])
  have atom : atomSolution Q f := by
    refine ⟨operateRow_zeroCoeff _ _ _,?_⟩
    rw [eq]
    exact ⟨1,by decide,basisSeed none,by simp [basisSeed,seedSequence,impulseSeed,Vone],Or.inl rfl⟩
  obtain ⟨sol,rat⟩ := atomSolutionData hs unit atom
  obtain ⟨k,bd⟩ := windowArchimedeanCost (growthSolution sol) j
  obtain ⟨d,clear⟩ := clearSolution sol rat j
  refine ⟨max k d,fun w hw => ?_⟩
  obtain ⟨m,mp,mb,mi⟩ := clear w hw
  refine ⟨m,mp,mb.trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)),?_⟩
  intro B a b row cap
  have shape : B = MvPowerSeries.monomial b (1:K)*U := by
    rw [← hu] at row
    rw [rayMonomial,MvPolynomial.coe_monomial] at row
    have e := congrArg (fun x : RowRing S => x*U) row
    simpa only [mul_assoc,mul_left_comm (↑u : RowRing S),show (↑u : RowRing S)*U = 1 from u.mul_inv,
      mul_one] using e
  rw [shape,MvPowerSeries.coeff_monomial_mul]
  split
  next le =>
    have below : index S (a-b) ≤ w^j := by
      have mul : index S (a-b) * index S b = index S a := by
        rw [← indexAdd,tsub_add_cancel_of_le le]
      exact (Nat.le_mul_of_pos_right _ (indexPos hs b)).trans (mul.le.trans cap)
    rw [one_mul,← impulseOperator_read hs]
    exact ⟨(bd w hw _ below).trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ w by omega))
      (le_max_left _ _)),mi _ below⟩
  next =>
    exact ⟨by simp,⟨0,by simp⟩⟩

end ArticleI.Manuscript
