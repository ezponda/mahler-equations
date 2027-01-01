import ArticleOne.I4DescensoRotationSymbols
import Exact.Roots
import Mathlib.Algebra.Ring.GeomSum

namespace I4Descenso.PrintedRotation
open ArticleI ArticleI.Manuscript Finset
open scoped Classical
noncomputable section

variable {S : Alphabet}

/-- Coefficient selection, used both for a periodic residue and for each
cell in the product of the one-coordinate partitions. -/
def mask (condition : (S →₀ ℕ) → Prop) (B : RowRing S) : RowRing S :=
  fun a => if condition a then MvPowerSeries.coeff a B else 0

@[simp] theorem coeffMask (condition : (S →₀ ℕ) → Prop) (B : RowRing S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (mask condition B) =
      if condition a then MvPowerSeries.coeff a B else 0 :=
  rfl

/-- All the masks preserve polynomial symbols, including the product
masks and every finite section. -/
theorem maskPolynomial (condition : (S →₀ ℕ) → Prop) (P : MvPolynomial S K) :
    ∃ Q : MvPolynomial S K, mask condition (P : RowRing S) = (Q : RowRing S) := by
  let Q : MvPolynomial S K :=
    ∑ a ∈ P.support.filter condition, MvPolynomial.monomial a (P.coeff a)
  refine ⟨Q,?_⟩
  apply MvPowerSeries.ext
  intro a
  rw [coeffMask,MvPolynomial.coeff_coe,MvPolynomial.coeff_coe]
  unfold Q
  rw [MvPolynomial.coeff_sum]
  by_cases h : a ∈ P.support.filter condition
  · rw [sum_eq_single a]
    · simp [MvPolynomial.coeff_monomial,(mem_filter.mp h).2]
    · intro b _ ne
      simp [MvPolynomial.coeff_monomial,ne]
    · exact fun abs => (abs h).elim
  · have z : (if condition a then P.coeff a else 0) = 0 := by
      split
      · exact MvPolynomial.notMem_support_iff.mp (fun ha => h (mem_filter.mpr ⟨ha,by assumption⟩))
      · rfl
    rw [z]
    symm
    exact sum_eq_zero fun b hb => by
      have ne : b ≠ a := fun e => h (e ▸ hb)
      simp [MvPolynomial.coeff_monomial,ne]

theorem pow_mod_of_root {m : ℕ} {a : K} (ha : a^m = 1) (n : ℕ) :
    a^(n%m) = a^n := by
  calc
    a^(n%m) = a^(n%m + m*(n/m)) := by rw [pow_add,pow_mul,ha,one_pow,mul_one]
    _ = a^n := congrArg (fun k => a^k) (Nat.mod_add_div n m)

theorem pow_eq_of_modEq {m : ℕ} {a : K} (ha : a^m = 1)
    {n r : ℕ} (eq : n ≡ r [MOD m]) : a^n = a^r := by
  rw [← pow_mod_of_root ha n,← pow_mod_of_root ha r]
  exact congrArg (fun j => a^j) eq

private theorem eqMod_of_pow {m : ℕ} (mp : 0 < m) {a : K} (ha : IsPrimitiveRoot a m)
    {n r : ℕ} (eq : a^n = a^r) : n % m = r % m :=
  ha.pow_inj (Nat.mod_lt _ mp) (Nat.mod_lt _ mp)
    ((pow_mod_of_root ha.pow_eq_one n).trans (eq.trans (pow_mod_of_root ha.pow_eq_one r).symm))

private theorem sumDyadicLike {m : ℕ} (mp : 0 < m) {ω : K} (primitive : IsPrimitiveRoot ω m)
    (n r : ℕ) :
    (∑ j : Fin m, ((m:K)⁻¹*((ω^j.val)^r)⁻¹)* (ω^j.val)^n) =
      if n%m = r%m then 1 else 0 := by
  have mn : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr mp.ne'
  have nz : ω ≠ 0 := primitive.ne_zero mp.ne'
  let u := (ω^r)⁻¹ * ω^n
  have rne : ω^r ≠ 0 := pow_ne_zero _ nz
  have e (j : Fin m) : ((m:K)⁻¹*((ω^j.val)^r)⁻¹)*(ω^j.val)^n = (m:K)⁻¹*u^j.val := by
    unfold u
    rw [mul_pow,inv_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      Nat.mul_comm r j.val,Nat.mul_comm n j.val,mul_assoc]
  simp_rw [e]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range]
  by_cases h : n%m = r%m
  · have uni : u = 1 := by
      unfold u
      rw [pow_eq_of_modEq primitive.pow_eq_one (show n ≡ r [MOD m] from h),
        inv_mul_cancel₀ rne]
    rw [ite_eq_left h,uni]
    simp [mn]
  · have une : u-1 ≠ 0 := by
      intro eq
      apply h
      apply eqMod_of_pow mp primitive
      have eq' : (ω^r)⁻¹ * ω^n = 1 := sub_eq_zero.mp eq
      simpa only [mul_one] using (inv_mul_eq_iff_eq_mul₀ rne).mp eq'
    have um : u^m = 1 := by
      unfold u
      rw [mul_pow,inv_pow,← pow_mul,← pow_mul,Nat.mul_comm r m,Nat.mul_comm n m,
        pow_mul,pow_mul,primitive.pow_eq_one,one_pow,one_pow,inv_one,mul_one]
    have eq := geom_sum_mul u m
    rw [um,sub_self] at eq
    rw [ite_eq_right h,(mul_eq_zero.mp eq).resolve_right une,mul_zero]

/-- The periodic mask is finite Fourier inversion of coordinate scalings
by m-th roots of unity. -/
theorem periodicFourier (p : S) {m : ℕ} (mp : 0 < m) {ω : K} (primitive : IsPrimitiveRoot ω m)
    (r : ℕ) (B : RowRing S) :
    mask (fun a => a p % m = r % m) B =
      ∑ j : Fin m, ((m:K)⁻¹*((ω^j.val)^r)⁻¹) • coordinateScale p (ω^j.val) B := by
  apply MvPowerSeries.ext
  intro a
  rw [coeffMask,map_sum]
  simp only [MvPowerSeries.coeff_smul,coeffCoordinateScale,← mul_assoc,← sum_mul,
    sumDyadicLike mp primitive]
  split <;> simp

theorem periodic_regular (p : S) {m : ℕ} (mp : 0 < m)
    (r : ℕ) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (mask (fun a => a p % m = r % m) B) := by
  let _ : NeZero m := ⟨mp.ne'⟩
  obtain ⟨ω,primitive⟩ := (enoughK m).prim
  rw [periodicFourier p mp primitive r B]
  exact regularLinear _ (fun _ => regularRescale _ reg) _

set_option maxHeartbeats 600000 in
/-- Discard the finitely many exceptional exponents from a periodic
residue by subtracting their finite sections. -/
theorem tailResidue_regular (p : S) (start : ℕ) {m : ℕ} (mp : 0 < m)
    (r : ℕ) {B : RowRing S} (reg : RegularOperator S B) :
    RegularOperator S (mask (fun a => start ≤ a p ∧ a p % m = r % m) B) := by
  let c (j : Fin start) : K := if j.val % m = r % m then 1 else 0
  let F (j : Fin start) : RowRing S := finiteSection p j.val B
  let A : RowRing S := ∑ j : Fin start, c j • F j
  have ar : RegularOperator S A := regularLinear F (fun j => finiteSection_regular p j.val reg) c
  have low (a : S →₀ ℕ) :
      MvPowerSeries.coeff a A =
        if a p < start ∧ a p % m = r % m then MvPowerSeries.coeff a B else 0 := by
    unfold A
    rw [map_sum]
    simp only [MvPowerSeries.coeff_smul,F,finiteSection_coeff]
    by_cases h : a p < start
    · let i : Fin start := ⟨a p,h⟩
      rw [sum_eq_single i]
      · simp only [c,i,h,true_and]
        split <;> simp only [one_mul,zero_mul,ite_true]
      · intro j _ ne
        have hn : a p ≠ j.val := fun e => ne (Fin.ext e.symm)
        rw [ite_eq_right hn,mul_zero]
      · exact fun abs => (abs (mem_univ i)).elim
    · rw [ite_eq_right (fun hs => h hs.1)]
      exact sum_eq_zero fun j _ => by
        have hn : a p ≠ j.val := fun eq => h (eq ▸ j.isLt)
        rw [ite_eq_right hn,mul_zero]
  have eq : mask (fun a => start ≤ a p ∧ a p % m = r % m) B =
      mask (fun a => a p % m = r % m) B-A := by
    apply MvPowerSeries.ext
    intro a
    rw [coeffMask,map_sub,coeffMask,low]
    have order : start ≤ a p ↔ ¬a p < start := not_lt.symm
    by_cases h : a p < start <;> by_cases q : a p % m = r % m <;>
      simp only [order,h,q,not_true_eq_false,not_false_eq_true,and_self,
        and_false,false_and,ite_false,ite_true,sub_zero,sub_self]
  rw [eq]
  exact regularSub (periodic_regular p mp r reg) ar

end
end I4Descenso.PrintedRotation
