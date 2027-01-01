import ArticleOne.I4BaseValuationProfile
import Mathlib.Data.Finsupp.Weight

noncomputable section
namespace I4Base.Valuation
open ArticleI Finset
open scoped Classical
variable {S : Alphabet}

def binomialRow (k : S →₀ ℕ) : RowRing S :=
  fun a => ∏ p : S, ((a p).choose (k p) : K)

def geometricRow (S : Alphabet) : RowRing S := fun _ => 1

@[simp] theorem binomialRow_zero : binomialRow (0 : S →₀ ℕ) = geometricRow S := by
  ext1 a
  simp [MvPowerSeries.coeff_apply, binomialRow, geometricRow]

theorem coeff_X_mul (φ : RowRing S) (p : S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (MvPowerSeries.X p * φ) =
      if 1 ≤ a p then MvPowerSeries.coeff (a - Finsupp.single p 1) φ else 0 := by
  simp only [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, Finsupp.single_le_iff, one_mul]

theorem binomialRow_step (p : S) (k : S →₀ ℕ) :
    (1 - MvPowerSeries.X p) * binomialRow (k + Finsupp.single p 1) =
      MvPowerSeries.X p * binomialRow k := by
  ext1 a
  let l := k + Finsupp.single p 1
  let prev := a - Finsupp.single p 1
  let r := ∏ j ∈ (univ : Finset S).erase p, ((a j).choose (k j) : K)
  have read (z w : S →₀ ℕ) (hz : ∀ j, j ≠ p → z j = a j) (hw : ∀ j, j ≠ p → w j = k j) :
      MvPowerSeries.coeff z (binomialRow w) = (z p).choose (w p) * r := by
    change (∏ j : S, ((z j).choose (w j) : K)) = _
    rw [← Finset.mul_prod_erase univ _ (mem_univ p)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [hz j (mem_erase.mp hj).1, hw j (mem_erase.mp hj).1]
  have hl (j : S) (ne : j ≠ p) : l j = k j := by
    simp [l,Finsupp.single_eq_of_ne ne]
  have hp (j : S) (ne : j ≠ p) : prev j = a j := by
    simp [prev,Finsupp.tsub_apply,Finsupp.single_eq_of_ne ne]
  have reads := read a l (fun _ _ => rfl) hl
  have readp := read prev l hp hl
  have readk := read prev k hp (fun _ _ => rfl)
  have lp : l p = k p + 1 := by simp [l]
  have ap : prev p = a p - 1 := by simp [prev,Finsupp.tsub_apply]
  rw [sub_mul,one_mul,map_sub,coeff_X_mul,coeff_X_mul]
  change MvPowerSeries.coeff a (binomialRow l) -
    (if 1 ≤ a p then MvPowerSeries.coeff prev (binomialRow l) else 0) =
      (if 1 ≤ a p then MvPowerSeries.coeff prev (binomialRow k) else 0)
  rw [reads,readp,readk,lp,ap]
  by_cases ha : 1 ≤ a p
  · rw [ite_eq_left ha, ite_eq_left ha, ← sub_mul]
    congr 1
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show a p ≠ 0 by omega)
    rw [hn,Nat.succ_sub_one,Nat.choose_succ_succ',Nat.cast_add,add_sub_cancel_right]
  · have az : a p = 0 := by omega
    simp [az]

def coordinateDenominator (p : S) : (RowRing S)ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp : IsUnit
    (MvPowerSeries.constantCoeff (1 - MvPowerSeries.X p : RowRing S)))).unit

@[simp] theorem coordinateDenominator_value (p : S) :
    (coordinateDenominator p : RowRing S) = 1 - MvPowerSeries.X p := IsUnit.unit_spec _

def binomialCoordinate (p : S) : RowRing S :=
  MvPowerSeries.X p * (↑((coordinateDenominator p)⁻¹) : RowRing S)

theorem binomialCoordinate_clear (p : S) :
    (1 - MvPowerSeries.X p) * binomialCoordinate p = MvPowerSeries.X p := by
  rw [binomialCoordinate, ← coordinateDenominator_value p, mul_left_comm, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, mul_one]

theorem binomialRow_bump (p : S) (k : S →₀ ℕ) :
    binomialRow (k + Finsupp.single p 1) = binomialCoordinate p * binomialRow k := by
  apply (coordinateDenominator p).isUnit.mul_left_cancel
  rw [coordinateDenominator_value, binomialRow_step, ← mul_assoc, binomialCoordinate_clear]

def operatorMonomial (a : S →₀ ℕ) : RowRing S := ∏ p : S, binomialCoordinate p ^ a p

@[simp] theorem operatorMonomial_zero : operatorMonomial (0 : S →₀ ℕ) = 1 := by
  simp [operatorMonomial]

theorem operatorMonomial_bump (p : S) (k : S →₀ ℕ) :
    operatorMonomial (k + Finsupp.single p 1) = binomialCoordinate p * operatorMonomial k := by
  simp only [operatorMonomial,Finsupp.add_apply,pow_add,Finset.prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [Finset.prod_eq_single p]
  · simp
  · intro j _ hj
    simp [Finsupp.single_eq_of_ne hj]
  · simp

theorem binomialRow_generate (k : S →₀ ℕ) :
    binomialRow k = operatorMonomial k * geometricRow S := by
  by_cases z : k = 0
  · simp [z]
  obtain ⟨p,hp⟩ := Finsupp.support_nonempty_iff.mpr z
  have a : Finsupp.single p 1 ≤ k :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp))
  let j := k - Finsupp.single p 1
  have eq : j + Finsupp.single p 1 = k := tsub_add_cancel_of_le a
  have jd : j.degree < k.degree := by
    have read := congrArg Finsupp.degree eq
    rw [map_add, Finsupp.degree_single] at read
    omega
  calc
    binomialRow k = binomialRow (j + Finsupp.single p 1) := congrArg binomialRow eq.symm
    _ = binomialCoordinate p * (operatorMonomial j * geometricRow S) := by
      rw [binomialRow_bump,binomialRow_generate j]
    _ = operatorMonomial k * geometricRow S := by rw [← mul_assoc,← operatorMonomial_bump,eq]
termination_by k.degree
decreasing_by exact jd

def geometricDenominator (S : Alphabet) : MvPolynomial S K := ∏ p : S, (1 - MvPolynomial.X p)

private def restrictedGeometric (U : Finset S) : RowRing S :=
  fun a => if ∀ p ∈ U, a p = 0 then 1 else 0

private theorem restrictedGeometric_step (U : Finset S) (p : S) (hn : p ∉ U) :
    (1 - MvPowerSeries.X p) * restrictedGeometric U = restrictedGeometric (insert p U) := by
  ext1 a
  let prev : S →₀ ℕ := a - Finsupp.single p 1
  have item (j : S) (hj : j ∈ U) : prev j = a j := by
    have ne : j ≠ p := fun h => hn (h ▸ hj)
    simp [prev,Finsupp.tsub_apply,Finsupp.single_eq_of_ne ne]
  have eq : (∀ j ∈ U, prev j = 0) ↔ (∀ j ∈ U, a j = 0) := by
    constructor <;> intro H j hj
    · simpa only [item j hj] using H j hj
    · rw [item j hj]
      exact H j hj
  rw [sub_mul,one_mul,map_sub,coeff_X_mul]
  change restrictedGeometric U a - (if 1 ≤ a p then restrictedGeometric U prev else 0) =
    restrictedGeometric (insert p U) a
  simp only [restrictedGeometric,eq,Finset.forall_mem_insert]
  by_cases pos : 1 ≤ a p
  · have ne : a p ≠ 0 := by omega
    simp [pos,ne]
  · have az : a p = 0 := by omega
    simp [az]

theorem geometricDenominator_clear :
    (geometricDenominator S : RowRing S) * geometricRow S = 1 := by
  have h (U : Finset S) :
      (∏ p ∈ U, (1 - MvPowerSeries.X p)) * geometricRow S = restrictedGeometric U := by
    induction U using Finset.induction_on with
    | empty => ext1 a; simp [geometricRow,restrictedGeometric,MvPowerSeries.coeff_apply]
    | insert p U hn ih =>
      rw [Finset.prod_insert hn,mul_assoc,ih,restrictedGeometric_step U p hn]
  change MvPolynomial.coeToMvPowerSeries.ringHom (∏ p : S, (1 - MvPolynomial.X p)) * geometricRow S = 1
  rw [map_prod]
  simp only [map_sub, map_one]
  simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_X]
  rw [h]
  ext1 a
  rw [MvPowerSeries.coeff_one]
  change (if ∀ p ∈ univ, a p = 0 then (1:K) else 0) = _
  have ea : (∀ p ∈ univ, a p = 0) ↔ a = 0 := by simp [DFunLike.ext_iff]
  simp only [ea]

end I4Base.Valuation
