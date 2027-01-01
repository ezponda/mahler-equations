import BandRankFailure
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Derivative

namespace I4Descenso.PrintedRotation
open ArticleI ArticleI.Manuscript Finset
open scoped Classical
noncomputable section

variable {S : Alphabet}

theorem regularLinear {I : Type} [Fintype I] (B : I → RowRing S)
    (regular : ∀ i, RegularOperator S (B i)) (c : I → K) :
    RegularOperator S (∑ i, c i • B i) := by
  obtain ⟨D,N,d,eq⟩ := commonBandDenominator S B regular
  exact ⟨_,D,d,eq c⟩

theorem regularMulPoly (P : MvPolynomial S K) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S ((P : RowRing S)*B) := by
  obtain ⟨N,D,d,eq⟩ := reg
  refine ⟨P*N,D,d,?_⟩
  rw [MvPolynomial.coe_mul,mul_left_comm,eq]

theorem regularSub {B A : RowRing S} (hb : RegularOperator S B) (ha : RegularOperator S A) :
    RegularOperator S (B-A) := by
  have h := regularLinear (![B,A] : Fin 2 → RowRing S)
    (fun i => by fin_cases i <;> assumption) (![1,-1] : Fin 2 → K)
  simpa [Fin.sum_univ_two,sub_eq_add_neg] using h

/-- Substituting a scalar times each variable preserves formal regularity,
even when some of the scalars are zero. -/
theorem rescalePolynomial (u : S → K) (P : MvPolynomial S K) :
    ∃ Q : MvPolynomial S K, Q.constantCoeff = P.constantCoeff ∧
      MvPowerSeries.rescale u (P : RowRing S) = (Q : RowRing S) := by
  let Q : MvPolynomial S K := ∑ m ∈ P.support,
    MvPolynomial.monomial m ((m.prod fun p j => u p ^ j)*P.coeff m)
  have read (m : S →₀ ℕ) :
      Q.coeff m = (m.prod fun p j => u p ^ j)*P.coeff m := by
    unfold Q
    rw [MvPolynomial.coeff_sum]
    by_cases h : m ∈ P.support
    · rw [sum_eq_single m]
      · simp
      · intro n _ hn
        simp [MvPolynomial.coeff_monomial,hn]
      · exact fun abs => (abs h).elim
    · rw [MvPolynomial.notMem_support_iff.mp h,mul_zero]
      exact sum_eq_zero fun n hn => by
        have ne : m ≠ n := fun e => h (e ▸ hn)
        simp [MvPolynomial.coeff_monomial,ne.symm]
  refine ⟨Q,?_,?_⟩
  · rw [MvPolynomial.constantCoeff_eq,MvPolynomial.constantCoeff_eq,read]
    simp
  · apply MvPowerSeries.ext
    intro m
    rw [MvPowerSeries.coeff_rescale,MvPolynomial.coeff_coe,MvPolynomial.coeff_coe,read]

theorem regularRescale (u : S → K) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (MvPowerSeries.rescale u B) := by
  obtain ⟨N,D,d,eq⟩ := reg
  obtain ⟨N',_,en⟩ := rescalePolynomial u N
  obtain ⟨D',hd,ed⟩ := rescalePolynomial u D
  refine ⟨N',D',hd.trans d,?_⟩
  rw [← ed,← en,← map_mul,eq]

def coordinateScale (p : S) (u : K) : RowRing S →+* RowRing S :=
  MvPowerSeries.rescale (fun q => if q = p then u else 1)

theorem coeffCoordinateScale (p : S) (u : K) (B : RowRing S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (coordinateScale p u B) = u^(a p)*MvPowerSeries.coeff a B := by
  rw [coordinateScale,MvPowerSeries.coeff_rescale]
  have e : (a.prod fun q j => (if q = p then u else 1)^j) = u^a p := by
    rw [Finsupp.prod_fintype _ _ (by simp),prod_eq_single p]
    · simp
    · intro q _ ne
      simp [ne]
    · simp
  rw [e]

theorem regularDerivative (p : S) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (MvPowerSeries.pderiv (R := K) p B) := by
  obtain ⟨N,D,d,eq⟩ := reg
  let N' := MvPolynomial.pderiv p N
  let D' := MvPolynomial.pderiv p D
  have derived := congrArg (MvPowerSeries.pderiv (R := K) p) eq
  have step : (D : RowRing S) * MvPowerSeries.pderiv (R := K) p B =
      (N' : RowRing S) - (D' : RowRing S)*B := by
    rw [(MvPowerSeries.pderiv (R := K) p).leibniz,MvPowerSeries.pderiv_coe,MvPowerSeries.pderiv_coe] at derived
    change (D : RowRing S)*MvPowerSeries.pderiv (R := K) p B + B*(D' : RowRing S) = _ at derived
    linear_combination derived
  refine ⟨D*N'-D'*N,D^2,by simp [d],?_⟩
  change MvPolynomial.coeToMvPowerSeries.ringHom (D^2) * MvPowerSeries.pderiv (R := K) p B =
    MvPolynomial.coeToMvPowerSeries.ringHom (D*N'-D'*N)
  rw [map_pow,map_sub,map_mul,map_mul]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  change _ = (D : RowRing S)*(N' : RowRing S) - (D' : RowRing S)*(N : RowRing S)
  calc
    _ = (D : RowRing S)*((D : RowRing S)*MvPowerSeries.pderiv (R := K) p B) := by ring
    _ = _ := by rw [step,← eq]; ring

def iterDerivative (p : S) : ℕ → RowRing S → RowRing S
  | 0, B => B
  | j+1, B => iterDerivative p j (MvPowerSeries.pderiv (R := K) p B)

theorem iterDerivative_regular (p : S) (j : ℕ) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (iterDerivative p j B) := by
  induction j generalizing B with
  | zero => exact reg
  | succ j ih => exact ih (regularDerivative p reg)

theorem iterDerivative_coeff (p : S) (j : ℕ) (B : RowRing S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (iterDerivative p j B) =
      MvPowerSeries.coeff (a+Finsupp.single p j) B * ((a p+1).ascFactorial j:K) := by
  induction j generalizing B with
  | zero => simp [iterDerivative]
  | succ j ih =>
    rw [iterDerivative,ih,MvPowerSeries.coeff_pderiv]
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,← Finsupp.single_add,add_assoc,
      Nat.ascFactorial_succ,Nat.cast_mul]
    push_cast
    ring

/-- The j-th finite section expressed by differentiation and evaluation
at the coordinate origin, with its original exponent restored. -/
def finiteSection (p : S) (j : ℕ) (B : RowRing S) : RowRing S :=
  (MvPolynomial.monomial (Finsupp.single p j) ((j.factorial:K)⁻¹) : RowRing S) *
    coordinateScale p 0 (iterDerivative p j B)

theorem finiteSection_regular (p : S) (j : ℕ) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (finiteSection p j B) :=
  regularMulPoly _ (regularRescale _ (iterDerivative_regular p j reg))

theorem finiteSection_coeff (p : S) (j : ℕ) (B : RowRing S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (finiteSection p j B) = if a p = j then MvPowerSeries.coeff a B else 0 := by
  rw [finiteSection,MvPolynomial.coe_monomial,MvPowerSeries.coeff_monomial_mul]
  by_cases le : j ≤ a p
  · rw [ite_eq_left (Finsupp.single_le_iff.mpr le)]
    by_cases eq : a p = j
    · rw [ite_eq_left eq,coeffCoordinateScale,iterDerivative_coeff,Finsupp.tsub_apply,
        Finsupp.single_eq_same,eq]
      rw [Nat.sub_self,pow_zero,one_mul,Nat.zero_add,Nat.one_ascFactorial,tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr le)]
      have fac : (j.factorial:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      calc
        _ = (j.factorial:K)⁻¹*(j.factorial:K)*MvPowerSeries.coeff a B := by ring
        _ = _ := by rw [inv_mul_cancel₀ fac,one_mul]
    · have ne : (a-Finsupp.single p j) p ≠ 0 := by
        rw [Finsupp.tsub_apply,Finsupp.single_eq_same]
        omega
      rw [ite_eq_right eq,coeffCoordinateScale,zero_pow ne,zero_mul,mul_zero]
  · rw [ite_eq_right (fun h => le (Finsupp.single_le_iff.mp h)),ite_eq_right (by omega : a p ≠ j)]

end
end I4Descenso.PrintedRotation
