import Mathlib

/-!
# The Bezoutian matrix (mult.tex 305–309)

For `h ∈ R[Y]` the successive differences give `h(Z) − h(Y) = ∑ₖ bezₖ(h) (Zₖ − Yₖ)` with
`deg bezₖ(h) ≤ deg h − 1`. For `P : Fin n → R[Y]` the matrix `M i j = bez_j(P i)` satisfies
`P(Z) − P(Y) = M (Z − Y)`, and `(h(Z) − h(Y)) det M ∈ (P(Z), P(Y))`.
-/

namespace A186

open MvPolynomial Matrix

noncomputable section

variable {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}

local notation "Bi" => MvPolynomial (Fin n ⊕ Fin n) R

/-- `Z_i` and `Y_i` in the ring of two sets of variables. -/
abbrev Zv (i : Fin n) : Bi := X (Sum.inl i)
abbrev Yv (i : Fin n) : Bi := X (Sum.inr i)

/-- The `k`-th successive difference of the monomial `α`. -/
noncomputable def bezMono (α : Fin n →₀ ℕ) (k : Fin n) : Bi :=
  (∏ i ∈ Finset.univ.erase k, if i < k then Zv i ^ α i else Yv i ^ α i) *
    ∑ t ∈ Finset.range (α k), Zv k ^ t * Yv k ^ (α k - 1 - t)

/-- The intermediate monomials `Z_{<k}^α Y_{≥k}^α`. -/
noncomputable def wMono (α : Fin n →₀ ℕ) (k : ℕ) : Bi :=
  ∏ i : Fin n, if i.val < k then Zv i ^ α i else Yv i ^ α i

lemma wMono_succ (α : Fin n →₀ ℕ) (k : ℕ) (hk : k < n) :
    wMono (R := R) α (k + 1) - wMono α k = bezMono α ⟨k, hk⟩ * (Zv ⟨k, hk⟩ - Yv ⟨k, hk⟩) := by
  set kk : Fin n := ⟨k, hk⟩ with hkk
  have hrest : ∀ i ∈ Finset.univ.erase kk,
      (if i.val < k + 1 then Zv (R := R) i ^ α i else Yv i ^ α i) =
        if i < kk then Zv i ^ α i else Yv i ^ α i := by
    intro i hi
    have hne : i.val ≠ k := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    by_cases h : i.val < k
    · have h' : i < kk := by simp [Fin.lt_def, hkk, h]
      simp [h', show i.val < k + 1 by omega]
    · have h' : ¬ i < kk := by simp [Fin.lt_def, hkk, h]
      simp [h', show ¬ i.val < k + 1 by omega]
  have hrest' : ∀ i ∈ Finset.univ.erase kk,
      (if i.val < k then Zv (R := R) i ^ α i else Yv i ^ α i) =
        if i < kk then Zv i ^ α i else Yv i ^ α i := by
    intro i hi
    by_cases h : i.val < k
    · have h' : i < kk := by simp [Fin.lt_def, hkk, h]
      simp [h', h]
    · have h' : ¬ i < kk := by simp [Fin.lt_def, hkk, h]
      simp [h', h]
  unfold wMono bezMono
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ kk),
    ← Finset.mul_prod_erase _ (fun i : Fin n => if i.val < k then Zv i ^ α i else Yv i ^ α i)
      (Finset.mem_univ kk),
    Finset.prod_congr rfl hrest, Finset.prod_congr rfl hrest']
  simp only [hkk, lt_add_one, ite_true, lt_irrefl, ite_false]
  rw [mul_assoc, geom_sum₂_mul]
  ring

lemma sum_bezMono (α : Fin n →₀ ℕ) :
    ∑ k, bezMono (R := R) α k * (Zv k - Yv k) =
      rename Sum.inl (monomial α (1 : R)) - rename Sum.inr (monomial α 1) := by
  have h0 : wMono (R := R) α 0 = rename Sum.inr (monomial α 1) := by
    simp only [wMono, Nat.not_lt_zero, ite_false, rename_monomial]
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hn : wMono (R := R) α n = rename Sum.inl (monomial α 1) := by
    simp only [wMono, Fin.is_lt, ite_true, rename_monomial]
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [← h0, ← hn, ← Finset.sum_range_sub (wMono α) n, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (wMono_succ α k.val k.2).symm

/-- Successive differences of `h`. -/
noncomputable def bez (h : MvPolynomial (Fin n) R) (k : Fin n) : Bi :=
  ∑ α ∈ h.support, h.coeff α • bezMono α k

lemma sum_bez (h : MvPolynomial (Fin n) R) :
    ∑ k, bez h k * (Zv k - Yv k) = rename Sum.inl h - rename Sum.inr h := by
  conv_rhs => rw [h.as_sum]
  simp only [bez, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [smul_mul_assoc, ← Finset.smul_sum, sum_bezMono, smul_sub]
  simp only [smul_eq_mul, mul_one, ← map_smul, smul_monomial]

lemma totalDegree_bezMono (α : Fin n →₀ ℕ) (k : Fin n) :
    (bezMono (R := R) α k).totalDegree ≤ (α.sum fun _ e => e) - 1 := by
  by_cases hk : α k = 0
  · simp [bezMono, hk]
  have hsum : (α.sum fun _ e => e) = ∑ i, α i := Finsupp.sum_fintype _ _ (fun _ => rfl)
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (∏ i ∈ Finset.univ.erase k,
      (if i < k then Zv (R := R) i ^ α i else Yv i ^ α i)).totalDegree ≤
      ∑ i ∈ Finset.univ.erase k, α i := by
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    split_ifs
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
    · exact (totalDegree_pow _ _).trans (by rw [totalDegree_X, mul_one])
  have h2 : (∑ t ∈ Finset.range (α k), Zv (R := R) k ^ t * Yv k ^ (α k - 1 - t)).totalDegree ≤
      α k - 1 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t ht => ?_)
    have ht' := Finset.mem_range.mp ht
    refine (totalDegree_mul _ _).trans ?_
    have a1 := (totalDegree_pow (Zv (R := R) k) t).trans (by rw [totalDegree_X, mul_one])
    have a2 := (totalDegree_pow (Yv (R := R) k) (α k - 1 - t)).trans
      (by rw [totalDegree_X, mul_one])
    omega
  have h3 : ∑ i, α i = α k + ∑ i ∈ Finset.univ.erase k, α i :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  omega

lemma totalDegree_bez (h : MvPolynomial (Fin n) R) (k : Fin n) :
    (bez h k).totalDegree ≤ h.totalDegree - 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  refine (totalDegree_smul_le (h.coeff α) (bezMono α k)).trans ((totalDegree_bezMono α k).trans ?_)
  have := le_totalDegree hα
  omega

/-- The Bezoutian matrix of `P`. -/
noncomputable def bezMat (P : Fin n → MvPolynomial (Fin n) R) : Matrix (Fin n) (Fin n) Bi :=
  Matrix.of fun i j => bez (P i) j

lemma bezMat_mulVec (P : Fin n → MvPolynomial (Fin n) R) (i : Fin n) :
    (bezMat P *ᵥ fun k => Zv k - Yv k) i = rename Sum.inl (P i) - rename Sum.inr (P i) := by
  simp only [mulVec, dotProduct, bezMat, of_apply]
  exact sum_bez (P i)

/-- `(Z_k − Y_k) det M = ∑ⱼ adj(M)_{kj} (P_j(Z) − P_j(Y))`. -/
lemma det_mul_sub (P : Fin n → MvPolynomial (Fin n) R) (k : Fin n) :
    (bezMat P).det * (Zv k - Yv k) =
      ∑ j, adjugate (bezMat P) k j * (rename Sum.inl (P j) - rename Sum.inr (P j)) := by
  have := congrFun (congrArg (fun A => A *ᵥ fun k => (Zv (R := R) k - Yv k))
    (adjugate_mul (bezMat P))) k
  simp only [← mulVec_mulVec, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  show ∑ j, adjugate (bezMat P) k j * (bezMat P *ᵥ fun k => Zv k - Yv k) j = _
  exact Finset.sum_congr rfl fun j _ => by rw [bezMat_mulVec]

/-- The ideal `(P(Z), P(Y))`. -/
def bideal (P : Fin n → MvPolynomial (Fin n) R) : Ideal Bi :=
  Ideal.span (Set.range (fun i => rename Sum.inl (P i)) ∪ Set.range fun i => rename Sum.inr (P i))

lemma sub_mem_bideal (P : Fin n → MvPolynomial (Fin n) R) (j : Fin n) :
    rename Sum.inl (P j) - rename Sum.inr (P j) ∈ bideal P :=
  sub_mem (Ideal.subset_span (Or.inl ⟨j, rfl⟩)) (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

/-- `(h(Z) − h(Y)) det M ∈ (P(Z), P(Y))`. -/
lemma diag_mem (P : Fin n → MvPolynomial (Fin n) R) (h : MvPolynomial (Fin n) R) :
    (rename Sum.inl h - rename Sum.inr h) * (bezMat P).det ∈ bideal P := by
  rw [← sum_bez, Finset.sum_mul]
  refine Ideal.sum_mem _ fun k _ => ?_
  rw [mul_assoc, mul_comm (Zv k - Yv k), det_mul_sub]
  exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (sub_mem_bideal P j))

/-- `deg det M ≤ n (b − 1)`. -/
lemma totalDegree_det (P : Fin n → MvPolynomial (Fin n) R) {b : ℕ}
    (hP : ∀ i, (P i).totalDegree ≤ b) : (bezMat P).det.totalDegree ≤ n * (b - 1) := by
  rw [det_apply']
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((((Equiv.Perm.sign σ : ℤ) : Bi)).totalDegree) = 0 := by
    rw [show (((Equiv.Perm.sign σ : ℤ) : Bi)) = C ((Equiv.Perm.sign σ : ℤ) : R) by simp,
      totalDegree_C]
  rw [h0, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (bezMat P (σ i) i).totalDegree ≤ ∑ _i : Fin n, (b - 1) :=
        Finset.sum_le_sum fun i _ => (totalDegree_bez _ _).trans (Nat.sub_le_sub_right (hP _) 1)
    _ = n * (b - 1) := by simp

end

end A186
