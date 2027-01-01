import Core.Statements
import Mathlib.Data.Prod.Lex

noncomputable section
namespace II105
open Finset
open scoped Classical

/-- Each row has a pivot whose other contributing rows have greater score.
Maximizing over the support of a relation eliminates those other rows. -/
theorem independentOfPivot {I J O K : Type*} [LinearOrder O] [Field K]
    (row : I → J → K) (score : I → O) (pivot : I → J)
    (diag : ∀ i, row i (pivot i) ≠ 0)
    (other : ∀ i k, k ≠ i → row k (pivot i) ≠ 0 → score i < score k) :
    LinearIndependent K row := by
  rw [linearIndependent_iff']
  intro s g he i hi
  by_contra hn
  let act := s.filter fun j => g j ≠ 0
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image act score
    (show act.Nonempty from ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩)
  have hj' := mem_filter.mp hj
  have h := congrFun he (pivot j)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
  rw [sum_eq_single j] at h
  · exact mul_ne_zero hj'.2 (diag j) h
  · intro k hk ne
    by_cases hz : g k = 0
    · simp [hz]
    have hz' : row k (pivot j) = 0 := by
      by_contra hh
      exact (not_lt_of_ge (hmax k (mem_filter.mpr ⟨hk,hz⟩))) (other j k ne hh)
    simp [hz']
  · exact fun h => (h hj'.1).elim

/-- Jets are indexed by (Euler order, first Hasse order, second Hasse order). -/
abbrev Jet := ℕ × ℕ × ℕ

def Jet.order (j : Jet) : ℕ := j.1 + j.2.1 + j.2.2

/-- The diagonal clause is the printed Euler factor. The support clause
permits any strictly lower jet in addition to the identical jet. -/
theorem jetRows {M K : Type*} [AddCancelCommMonoid M] [Field K] [CharZero K]
    (R : Finset (M × Jet)) (lam : M →+ ℝ) (letters : Finset M) (d : M)
    (_hd : d ∈ letters) (exposed : ∀ e ∈ letters, e ≠ d → lam e < lam d)
    (a : M → K) (qexp : ℕ) (hq : qexp ≠ 0)
    (row : ↥R → M × Jet → K)
    (ha : ∀ n : ↥R, a n.val.1 ≠ 0)
    (diag : ∀ i, row i (i.val.1+d,i.val.2) = (qexp:K)^i.val.2.1 * a i.val.1)
    (supp : ∀ i n j, row i (n,j) ≠ 0 → ∃ e ∈ letters,
      i.val.1+e = n ∧ (j = i.val.2 ∨ j.order < i.val.2.order)) :
    LinearIndependent K row := by
  apply independentOfPivot row (fun i => toLex (lam i.val.1,i.val.2.order))
    (fun i => (i.val.1+d,i.val.2))
  · intro i
    rw [diag]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)) (ha i)
  · intro i k ne nz
    obtain ⟨e,he,eq,hjet⟩ := supp k _ _ nz
    have hh := congrArg lam eq
    simp only [map_add] at hh
    by_cases ed : e = d
    · subst e
      have same := add_right_cancel eq
      have less : i.val.2.order < k.val.2.order := by
        rcases hjet with hj|hj
        · exact (ne (Subtype.ext (Prod.ext same hj.symm))).elim
        · exact hj
      rw [show lam k.val.1 = lam i.val.1 from congrArg lam same]
      exact Prod.Lex.right _ less
    · apply Prod.Lex.left
      linarith [exposed e he ed]

/-- Leibniz coefficient for one branch. The first coordinate is Euler and
the two parameter coordinates are Hasse orders. -/
def jetCoeff {K : Type*} [Field K] (h : ℕ) (weight : Jet → K) (parentJet childJet : Jet) : K :=
  if childJet.1 ≤ parentJet.1 ∧ childJet.2.1 ≤ parentJet.2.1 ∧ childJet.2.2 ≤ parentJet.2.2 then
    (parentJet.1.choose childJet.1 : K) * (h:K)^childJet.1 *
      weight (parentJet.1-childJet.1,parentJet.2.1-childJet.2.1,parentJet.2.2-childJet.2.2)
  else 0

theorem jetCoeffDiagonal {K : Type*} [Field K] (h : ℕ) (weight : Jet → K) (j : Jet) :
    jetCoeff h weight j j = (h:K)^j.1 * weight (0,0,0) := by
  simp [jetCoeff]

theorem jetCoeffSupport {K : Type*} [Field K] (h : ℕ) (weight : Jet → K) (j k : Jet)
    (nz : jetCoeff h weight j k ≠ 0) : k = j ∨ k.order < j.order := by
  by_cases hh : k.1 ≤ j.1 ∧ k.2.1 ≤ j.2.1 ∧ k.2.2 ≤ j.2.2
  · rcases j with ⟨j,r,s⟩
    rcases k with ⟨k,u,v⟩
    change k ≤ j ∧ u ≤ r ∧ v ≤ s at hh
    rcases hh with ⟨hhj,hhr,hhs⟩
    by_cases hj : k=j ∧ u=r ∧ v=s
    · obtain ⟨rfl,rfl,rfl⟩ := hj
      exact Or.inl rfl
    · right
      change k+u+v < j+r+s
      omega
  · exact (nz (by simp [jetCoeff,hh])).elim

/-- On the explicit coefficient arrays the triangularity premises of
jetRows are consequences, including when several paths reach one child. -/
theorem leibnizRows {M K : Type*} [AddCancelCommMonoid M] [Field K] [CharZero K]
    (R : Finset (M × Jet)) (lam : M →+ ℝ) (letters : Finset M) (d : M)
    (hd : d ∈ letters) (exposed : ∀ e ∈ letters, e ≠ d → lam e < lam d)
    (a : M → M → Jet → K) (qexp : M → ℕ) (hq : qexp d ≠ 0)
    (ha : ∀ n : ↥R, a n.val.1 d (0,0,0) ≠ 0) :
    LinearIndependent K (fun (i : ↥R) (k : M × Jet) => ∑ e ∈ letters,
      if i.val.1 + e = k.1 then jetCoeff (qexp e) (a i.val.1 e) i.val.2 k.2 else 0) := by
  let row (i : ↥R) (k : M × Jet) := ∑ e ∈ letters,
    if i.val.1 + e = k.1 then jetCoeff (qexp e) (a i.val.1 e) i.val.2 k.2 else 0
  change LinearIndependent K row
  apply jetRows R lam letters d hd exposed (fun n => a n d (0,0,0)) (qexp d) hq row ha
  · intro i
    unfold row
    rw [Finset.sum_eq_single d]
    · simp [jetCoeffDiagonal]
    · intro e _ ne
      exact ite_eq_right (fun he => ne (add_left_cancel he))
    · exact fun h => (h hd).elim
  · intro i n j nz
    unfold row at nz
    obtain ⟨e,he,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    by_cases heq : i.val.1 + e = n
    · refine ⟨e,he,heq,jetCoeffSupport (qexp e) (a i.val.1 e) _ _ ?_⟩
      simpa [heq] using hn
    · exact (hn (by simp [heq])).elim

end II105
