import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoIsolate
namespace I4Descenso
open ArticleI ArticleI.Manuscript Real Filter Finset PowerSeries Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {D J Q budget : ℕ} {ρ δ m η : ℝ}

theorem filterNonzero (M : Mesh S J Q δ ρ m) (cat : Catalogue S budget (boxes S J))
    (qp : 0 < Q) (b : Bool) : coeff 0 (M.filterSide cat b) ≠ 0 := by
  rw [coeff_zero_eq_constantCoeff_apply,filterSide,map_prod]
  apply prod_ne_zero_iff.mpr
  intro j hj
  have pos : 0 < M.H j := by
    exact_mod_cast (show (0:ℝ) < M.H j from lt_of_lt_of_le (by positivity) (M.high j (mem_filter.mp hj).1))
  rw [← coeff_zero_eq_constantCoeff_apply,W,coeff_mk]
  simpa using (cat.good _ pos).1.ne'

theorem eCoeff (L : Columns S I) (M : Mesh S J Q δ ρ m) (i : I) (e : L.f i = 0)
    (n : ℕ) :
    coeff n (M.plus L i) =
      if n ∈ Plan.allowed S n ∧ Q ≤ n^2 then L.psi i n 1 else 0 := by
  rw [Mesh.plus,coeff_mk]
  simp only [inputSeed,e,ite_true,coeff_monomial,Finset.sum_ite_eq]
  simp [Mesh.pos,e]

theorem readE [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (L : Columns S I) :
    ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S → ∀ M : Mesh S J Q δ ρ m, ∀ i, L.f i = 0 →
      coeff Q (M.filterSide cat true * M.plus L i) = coeff 0 (M.filterSide cat true)*L.psi i Q 1 := by
  filter_upwards [isolate hs h cat,eventually_gt_atTop (0:ℕ)] with Q sep qp
  intro sm M i e
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_eq_single_of_mem 0
    (mem_range.mpr (by omega))]
  · have le : Q ≤ Q^2 := by rw [sq]; exact Nat.le_mul_of_pos_left Q qp
    simp [eCoeff L M i e,Plan.allowed,qp,sm,le]
  intro j hj ne
  by_contra nz
  obtain ⟨left,right⟩ := mul_ne_zero_iff.mp nz
  rw [eCoeff L M i e] at right
  split at right
  · next valid =>
    have data := (mem_filter.mp valid.1).2
    exact ne (sep sm M j (Q-j) (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj)))
      data.1 data.2 left)
  · contradiction

variable [Fintype I] [Nonempty I]
open MvPolynomial in
theorem detectE [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (L : Columns S I) :
    ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S → ∀ M : Mesh S J Q δ ρ m,
      ∀ (P : MP I) (d : ℕ), P.totalDegree = d+1 →
      (∀ i, L.f i ≠ 0 → pderiv i (homogeneousComponent (d+1) P) = 0) →
      (∑ i ∈ univ.filter (fun i => L.f i = 0),
        L.psi i Q 1 • pderiv i (homogeneousComponent (d+1) P)) ≠ 0 →
      Tx Q (M.filterSide cat true) (M.plus L) P ≠ 0 ∧
        (Tx Q (M.filterSide cat true) (M.plus L) P).totalDegree = d := by
  filter_upwards [readE hs h cat L,Mesh.zeroAt hs h J cat,eventually_gt_atTop (0:ℕ)] with Q read zero qp
  intro sm M P d degree inactive active
  apply detect P Q d _ _ degree (zero M)
  have nonzero := smul_ne_zero (filterNonzero M cat qp true) active
  rw [Finset.smul_sum,sum_filter] at nonzero
  unfold gradient
  convert nonzero using 1
  apply sum_congr rfl
  intro i _
  by_cases e : L.f i = 0
  · simp [e,read sm M i e,mul_smul]
  · simp [e,inactive i e]
end
end I4Descenso
