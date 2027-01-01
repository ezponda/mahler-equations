import AtomBandCosts
import WindowRowInverse

/-! Quantitative inversion of actual coefficient-row bases. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
variable {S : Alphabet}

/-- At any scale, rational entries and the determinant bound give a
uniform polynomial cost for every eligible row basis. The denominator
is selected before either the rows or the exponents. -/
theorem atomBandUniformInverses (hs : PrimeSet S) (Q : MvPolynomial S ℚ)
    (unit : MvPolynomial.constantCoeff (rationalOp Q) = 1) (j : ℕ)
    (I : Type) [Fintype I] [DecidableEq I] :
    ∃ k : ℕ, ∀ w : ℕ, 2 ≤ w → ∃ m : ℕ, 0 < m ∧ m ≤ w^k ∧
      ∀ (B : I → RowRing S) (a b : I → S →₀ ℕ),
      (∀ i, (rationalOp Q : RowRing S)*B i = (rayMonomial S (b i) : MvPolynomial S K)) →
      (∀ i, index S (a i) ≤ w^j) →
      LinearIndependent K (fun i t => MvPowerSeries.coeff (a i) (B t)) →
      ∃ (A : Matrix I I ℚ),
        (∀ i t, algebraMap ℚ K (A i t) = MvPowerSeries.coeff (a i) (B t)) ∧
        A.det ≠ 0 ∧
        (∀ i t, |(A⁻¹) i t| ≤ (w:ℚ)^k) := by
  obtain ⟨k,cost⟩ := atomBandRowCosts hs Q unit j
  let c := Fintype.card (Equiv.Perm I)
  let n := Fintype.card I
  let k' := k+c+(k+k)*n
  have kk : k ≤ k' := by dsimp [k']; omega
  refine ⟨k',fun w hw => ?_⟩
  obtain ⟨m,mp,mb,clear⟩ := cost w hw
  refine ⟨m,mp,mb.trans (Nat.pow_le_pow_right (by omega) kk),?_⟩
  intro B a b row cap ind
  choose z hz using fun i t => (clear (B t) (a i) (b t) (row t) (cap i)).2
  let A : Matrix I I ℚ := fun i t => (z i t : ℚ)/m
  have mr : (m:ℚ) ≠ 0 := by exact_mod_cast mp.ne'
  have mk : (m:K) ≠ 0 := by exact_mod_cast mp.ne'
  have compare (i t : I) : algebraMap ℚ K (A i t) = MvPowerSeries.coeff (a i) (B t) := by
    change algebraMap ℚ K ((z i t : ℚ)/m) = _
    rw [map_div₀,map_intCast,map_natCast,div_eq_iff mk,mul_comm]
    exact (hz i t).symm
  have nz : A.det ≠ 0 := by
    let C : Matrix I I K := A.map (algebraMap ℚ K)
    have h : LinearIndependent K C.row := by
      convert ind using 1
      funext i t
      exact compare i t
    have d := (Matrix.isUnit_iff_isUnit_det C).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h)
    intro e
    have ce : C.det = algebraMap ℚ K A.det := (RingHom.map_det _ _).symm
    rw [ce,e,map_zero] at d
    exact not_isUnit_zero d
  have magnitude (i t : I) : |A i t| ≤ (w:ℚ)^k := by
    have h := (clear (B t) (a i) (b t) (row t) (cap i)).1
    rw [← compare i t,show embed (algebraMap ℚ K (A i t)) = (A i t:ℂ) by simp,
      Complex.norm_ratCast] at h
    exact_mod_cast h
  have unitCost : (1:ℚ) ≤ (w:ℚ)^k :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ w by omega))
  have clearA (i t : I) : (m:ℚ)*A i t = (z i t : ℤ) := by
    change (m:ℚ)*((z i t:ℚ)/m) = _
    rw [mul_comm,div_mul_cancel₀ _ mr]
  refine ⟨A,compare,nz,fun i t => ?_⟩
  have r := windowRationalInverseBound A ((w:ℚ)^k) unitCost m mp z magnitude clearA nz i t
  have wc : (0:ℚ) ≤ w := Nat.cast_nonneg w
  have ccap : (c:ℚ) ≤ (w:ℚ)^c :=
    by exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hw c)
  have mcap : (m:ℚ) ≤ (w:ℚ)^k := by exact_mod_cast mb
  have p : (c:ℚ)*((m:ℚ)*(w:ℚ)^k)^n ≤ (w:ℚ)^(c+(k+k)*n) := by
    rw [pow_add,pow_mul,pow_add]
    apply mul_le_mul ccap _ (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right mcap (pow_nonneg wc _)) _
  exact r.trans (p.trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ w by omega))
    (by dsimp [k']; omega)))

end ArticleI.Manuscript
