import Exact.Family

/-! Division-free elimination over a fixed alphabet of operators. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
variable {S : Alphabet} {ι : Type}

def rowOp (S : Alphabet) (s : Finset ι) (a : ι → MvPolynomial S K) (f : ι → Series) :=
  ∑ j ∈ s, applyOp S (a j) (f j)

theorem rowCross (hs : PrimeSet S) {s : Finset ι}
    (P Q : MvPolynomial S K) (a b : ι → MvPolynomial S K) {f : ι → Series}
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (u : rowOp S s a f ∈ family hs) (v : rowOp S s b f ∈ family hs) :
    rowOp S s (fun j => P*a j-Q*b j) f ∈ family hs := by
  have prod (D : MvPolynomial S K) (c : ι → MvPolynomial S K) :
      applyOp S D (rowOp S s c f) = rowOp S s (fun j => D*c j) f := by
    obtain ⟨l,e⟩ := opLinear hs D
    rw [← e,rowOp,rowOp,map_sum]
    exact sum_congr rfl (fun i _ => by rw [e,opMul hs _ _ (z i)])
  have h := (family hs).sub_mem (opFamily hs P u) (opFamily hs Q v)
  rw [prod,prod,rowOp,rowOp,← sum_sub_distrib] at h
  simpa only [rowOp,opSub] using h

theorem eliminateSystem (hs : PrimeSet S) (s : Finset ι) (f : ι → Series)
    (z : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (A : ι → ι → MvPolynomial S K)
    (diag : ∀ i ∈ s, ∀ j ∈ s, constantCoeff (A i j) ≠ 0 ↔ i = j)
    (rows : ∀ i ∈ s, rowOp S s (A i) f ∈ family hs) :
    ∀ i ∈ s, f i ∈ family hs := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp
  | @insert k s hk ih =>
    let B := fun i j => A k k*A i j - A i k*A k j
    have d := diag k (mem_insert_self _ _)
    have nz := (d k (mem_insert_self _ _)).mpr rfl
    have db (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
        constantCoeff (B i j) ≠ 0 ↔ i = j := by
      have ne : k ≠ j := by rintro rfl; exact hk hj
      have zero := not_not.mp (mt (d j (mem_insert_of_mem hj)).mp ne)
      rw [show B i j = A k k*A i j - A i k*A k j from rfl,map_sub,map_mul,map_mul,zero,mul_zero,sub_zero,
        mul_ne_zero_iff, and_iff_right nz]
      exact diag i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have rb (i) (hi : i ∈ s) : rowOp S s (B i) f ∈ family hs := by
      have u := rowCross hs (A k k) (A i k) (A i) (A k) z
        (rows i (mem_insert_of_mem hi)) (rows k (mem_insert_self _ _))
      rw [rowOp,sum_insert hk,mul_comm (A k k) (A i k),sub_self,opZero,zero_add] at u
      exact u
    have old := ih B db rb
    intro i hi
    rcases mem_insert.mp hi with rfl|e
    · have h := rows i (mem_insert_self _ _)
      rw [rowOp,sum_insert hk] at h
      have r : rowOp S s (A i) f ∈ family hs := Submodule.sum_mem _ (fun j hj =>
        opFamily hs (A i j) (old j hj))
      exact cancelFamily hs (z i) _ nz ((Submodule.add_mem_iff_left _ r).mp h)
    · exact old i e
end ArticleI
