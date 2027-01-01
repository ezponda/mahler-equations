import ArticleOne.I4ContactoColumnDivision
import ArticleOne.I4ContactoPrintedWeight

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

def GrlexBefore {r : ℕ} (u v : Fin r → ℕ) : Prop :=
  (∑ j, u j) < (∑ j, v j) ∨
    (∑ j, u j) = (∑ j, v j) ∧ ∃ j, (∀ a < j, u a = v a) ∧ u j < v j

private theorem grlexComparison {r : ℕ} {u v : Fin r → ℕ} (ne : u ≠ v) :
    GrlexBefore u v ∨ GrlexBefore v u := by
  rcases lt_trichotomy (∑ j, u j) (∑ j, v j) with less | same | greater
  · exact Or.inl (Or.inl less)
  · let changed := univ.filter fun j => u j ≠ v j
    have nonempty : changed.Nonempty := by
      by_contra e
      apply ne
      funext j
      by_contra h
      exact e ⟨j,mem_filter.mpr ⟨mem_univ j,h⟩⟩
    let j := changed.min' nonempty
    have mem : j ∈ changed := min'_mem changed nonempty
    have diff : u j ≠ v j := (mem_filter.mp mem).2
    have before (a : Fin r) (ha : a < j) : u a = v a := by
      by_contra e
      exact ha.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ a,e⟩))
    exact (lt_or_gt_of_ne diff).imp
      (fun lt => Or.inr ⟨same,j,before,lt⟩)
      (fun lt => Or.inr ⟨same.symm,j,fun a ha => (before a ha).symm,lt⟩)
  · exact Or.inr (Or.inl greater)

private theorem grlexWeightLt {r d : ℕ} (hr : 0 < r) {u v : Fin r → ℕ}
    (cap : (∑ j, u j) ≤ d) (lower : GrlexBefore u v) :
    printedPrivateWeight d u < printedPrivateWeight d v := by
  rcases lower with deg | ⟨deg,j,before,less⟩
  · exact printedPrivateWeight_decreasesDegree hr cap deg
  · exact printedPrivateWeight_decreasesLex cap deg j before less

abbrev BlockExponent (k r : ℕ) := (Fin k × Fin r) →₀ ℕ

def printedBlockMass (k r d : ℕ) : BlockExponent k r →+ ℕ where
  toFun v := ∑ j, v j * ((d+2)^r+(d+2)^(r-1-j.2.val))
  map_zero' := by simp
  map_add' u v := by simp only [Finsupp.add_apply,Nat.add_mul,sum_add_distrib]

private theorem blockMassSplit {k r d : ℕ} (v : BlockExponent k r) :
    printedBlockMass k r d v = ∑ i, printedPrivateWeight d (fun j => v (i,j)) := by
  change (∑ j : Fin k × Fin r, v j*((d+2)^r+(d+2)^(r-1-j.2.val))) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp only [printedPrivateWeight,Nat.mul_add,sum_add_distrib,← sum_mul]
  rw [mul_comm (∑ j, v (i,j))]

theorem printedBlockMass_length {k r d ℓ : ℕ} {v : BlockExponent k r} (cap : v.degree ≤ ℓ) :
    printedBlockMass k r d v ≤ ℓ*(d+2)^(r+1) := by
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type] at cap
  rw [blockMassSplit]
  calc
    _ ≤ ∑ i : Fin k, (∑ j : Fin r, v (i,j))*(d+2)^(r+1) :=
      sum_le_sum fun i _ => printedPrivateWeight_length (fun j => v (i,j)) le_rfl
    _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ cap

private theorem printedBlockMass_pos {k r d : ℕ} {v : BlockExponent k r} (nonzero : v ≠ 0) :
    0 < printedBlockMass k r d v := by
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact nonzero (by ext j; exact h j)
  apply lt_of_lt_of_le _ (single_le_sum
    (f:=fun i : Fin k × Fin r => v i*((d+2)^r+(d+2)^(r-1-i.2.val)))
    (fun _ _ => Nat.zero_le _) (mem_univ j))
  exact Nat.mul_pos (Nat.pos_of_ne_zero hj) (by positivity)

def inPrivateBlock {k r : ℕ} (i : Fin k) (v : BlockExponent k r) : Prop :=
  ∀ j, j.1 ≠ i → v j = 0

private theorem blockDegree {k r : ℕ} {i : Fin k} {v : BlockExponent k r}
    (h : inPrivateBlock i v) : v.degree = ∑ j : Fin r, v (i,j) := by
  rw [Finsupp.degree_eq_sum,Fintype.sum_prod_type]
  apply sum_eq_single_of_mem i (mem_univ i)
  intro j _ hj
  exact sum_eq_zero fun a _ => h (j,a) hj

private theorem blockMass {k r d : ℕ} {i : Fin k} {v : BlockExponent k r}
    (h : inPrivateBlock i v) :
    printedBlockMass k r d v = printedPrivateWeight d (fun j => v (i,j)) := by
  rw [blockMassSplit]
  apply sum_eq_single_of_mem i (mem_univ i)
  intro j _ hj
  simp [printedPrivateWeight,fun a : Fin r => h (j,a) hj]

/-- Hypotheses read from an actual block equation in the free polynomial ring. -/
def BlockEquation {Y : Type} {k r : ℕ} (i : Fin k) (h d : ℕ)
    (P : PrivatePolynomial Y (Fin k × Fin r)) : Prop :=
  (∃ u ∈ P.support, u ≠ 0) ∧
    ∀ u ∈ P.support, inPrivateBlock i u ∧ u.degree ≤ d ∧ Degrees h d (P.coeff u)

set_option maxHeartbeats 1500000 in
theorem grlexDivisionRow {Y : Type} {k r h d : ℕ} {i : Fin k} (hr : 0 < r)
    (P : PrivatePolynomial Y (Fin k × Fin r)) (rules : BlockEquation i h d P) :
    ∃ row : DivisionRow Y (Fin k × Fin r) h d (printedBlockMass k r d),
      row.polynomial = P ∧ row.lead ∈ P.support ∧
      row.leadingCoeff = P.coeff row.lead ∧
      ∀ v ∈ P.support, v ≠ row.lead →
        GrlexBefore (fun j : Fin r => v (i,j)) (fun j : Fin r => row.lead (i,j)) := by
  let w := printedBlockMass k r d
  obtain ⟨u,hu,active⟩ := rules.1
  obtain ⟨m,hm,largest⟩ := exists_max_image P.support w ⟨u,hu⟩
  have pos := (printedBlockMass_pos (d:=d) active).trans_le (largest u hu)
  have grlex (v : BlockExponent k r) (hv : v ∈ P.support) (ne : v ≠ m) :
      GrlexBefore (fun j : Fin r => v (i,j)) (fun j : Fin r => m (i,j)) := by
    have distinct : (fun j : Fin r => v (i,j)) ≠ (fun j : Fin r => m (i,j)) := by
      intro eq
      apply ne
      ext s
      rcases s with ⟨j,l⟩
      by_cases ji : j = i
      · subst j
        exact congrFun eq l
      · exact ((rules.2 v hv).1 (j,l) ji).trans ((rules.2 m hm).1 (j,l) ji).symm
    rcases grlexComparison distinct with before | after
    · exact before
    · exfalso
      have drop := grlexWeightLt hr ((blockDegree (rules.2 m hm).1).symm.trans_le (rules.2 m hm).2.1) after
      rw [← blockMass (rules.2 m hm).1,← blockMass (rules.2 v hv).1] at drop
      exact (not_lt_of_ge (largest v hv)) drop
  let row : DivisionRow Y (Fin k × Fin r) h d w := {
    lead := m
    leadingCoeff := P.coeff m
    tail := P.support.erase m
    coeff := P.coeff
    nonzero := mem_support_iff.mp hm
    positive := pos
    leadingBound := (rules.2 m hm).2.2
    coeffBound := fun v hv => (rules.2 v (mem_of_mem_erase hv)).2.2
    weightDrop := by
      intro v hv
      have inside := mem_of_mem_erase hv
      have degree := (blockDegree (rules.2 v inside).1).symm.trans_le (rules.2 v inside).2.1
      change printedBlockMass k r d v < printedBlockMass k r d m
      rw [blockMass (rules.2 v inside).1,blockMass (rules.2 m hm).1]
      exact grlexWeightLt hr degree (grlex v inside (ne_of_mem_erase hv))
    totalDrop := by
      intro v hv
      have inside := mem_of_mem_erase hv
      rw [blockDegree (rules.2 v inside).1,blockDegree (rules.2 m hm).1]
      rcases grlex v inside (ne_of_mem_erase hv) with less | ⟨eq,_,_,_⟩
      · exact less.le
      · exact eq.le
  }
  refine ⟨row,?_,hm,rfl,grlex⟩
  change C (P.coeff m) * privateMonomial m +
      (∑ v ∈ P.support.erase m, C (P.coeff v) * privateMonomial v) = P
  simp only [privateMonomial,C_mul_monomial,mul_one]
  rw [add_comm,sum_erase_add _ _ hm]
  exact P.as_sum.symm

/-- Grlex heads and the exact printed common power work simultaneously for
all private monomials through degree ℓ. -/
theorem printedGrlexDivision {Y : Type} {k r h d : ℕ} (hr : 0 < r)
    (P : Fin k → PrivatePolynomial Y (Fin k × Fin r))
    (rules : ∀ i, BlockEquation i h d (P i)) :
    ∃ (m : Fin k → BlockExponent k r) (a : Fin k → Form Y),
      (∀ i, m i ∈ (P i).support ∧ a i = (P i).coeff (m i) ∧ a i ≠ 0 ∧
        ∀ v ∈ (P i).support, v ≠ m i →
          GrlexBefore (fun j : Fin r => v (i,j)) (fun j : Fin r => m i (i,j))) ∧
      ∀ (ℓ : ℕ), let b := ℓ*(d+2)^(r+1)
        let D := (∏ i, a i)^b
        D ≠ 0 ∧ ∀ u : BlockExponent k r, u.degree ≤ ℓ →
          ∃ (R : PrivatePolynomial Y (Fin k × Fin r)) (Q : Fin k → PrivatePolynomial Y (Fin k × Fin r)),
            C D * privateMonomial u = R + ∑ i, Q i * P i ∧
            ColumnBounds (k*b*h) (k*b*d) (fun v => v.degree ≤ ℓ ∧ avoidsLeading (fun j => m j) v) R ∧
            ∀ i, ColumnBounds (k*b*h) (k*b*d) (fun v => v.degree ≤ ℓ) (Q i) := by
  choose row pol head coeff lower using fun i => grlexDivisionRow hr (P i) (rules i)
  refine ⟨(fun i => (row i).lead),(fun i => (row i).leadingCoeff),
    fun i => ⟨head i,coeff i,(row i).nonzero,lower i⟩,?_⟩
  intro ℓ b D
  refine ⟨pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _ => (row i).nonzero)),?_⟩
  intro u cap
  obtain ⟨R,Q,identity,bR,bQ⟩ := dividePrivateColumn row b cap
    (printedBlockMass_length (d:=d) cap)
  have ah : k*h*b = k*b*h := by ac_rfl
  have ad : k*d*b = k*b*d := by ac_rfl
  exact ⟨R,Q,by simpa only [pol] using identity,by simpa only [ah,ad] using bR,
    fun i => by simpa only [ah,ad] using bQ i⟩

end
end I4Contacto
