import ArticleOne.BClear
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {I : Type} {h Q j d M : ℕ}

def slice (Q j : ℕ) (P : Poly I) : Poly I :=
  ∑ s ∈ P.support, monomial s (sect Q j (P.coeff s))

theorem slice_coeff (P : Poly I) (m : I →₀ ℕ) :
    (slice Q j P).coeff m = sect Q j (P.coeff m) := by
  classical
  rw [slice,coeff_sum]
  simp only [coeff_monomial,Finset.sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h,map_zero]

theorem slice_eval (hj : j < Q) (P : Poly I) (v : I → PowerSeries K) :
    eval v (slice Q j P) =
    sect Q j (eval (fun i => PowerSeries.expand Q (by omega) (v i)) P) := by
  rw [slice,map_sum,eval_eq _ P,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [eval_monomial,mul_comm (P.coeff s),mul_comm]
  unfold Finsupp.prod
  rw [← sect_mul hj]
  simp only [map_prod,map_pow]

theorem slice_short (hj : h < j) (P : Poly I) (l : Short (h+d*(Q*M)) P) (hq : 0 < Q) :
    Short (d*M) (slice Q j P) := by
  intro m n hn
  rw [slice_coeff,sect_coeff]
  apply l
  have E := Nat.mul_lt_mul_of_pos_left hn hq
  rw [show d*(Q*M) = Q*(d*M) by ring]
  omega

theorem degree_exact {P : Poly I}
    (nz : ∃ m, d = Finsupp.degree m + 1 ∧ P.coeff m ≠ 0)
    (hi : ∀ m, d ≤ Finsupp.degree m → P.coeff m = 0) :
    P ≠ 0 ∧ P.totalDegree + 1 = d := by
  obtain ⟨m,e,n⟩ := nz
  have hm := mem_support_iff.mpr n
  have low : Finsupp.degree m ≤ P.totalDegree := le_totalDegree hm
  have ub : P.totalDegree ≤ d-1 := by
    apply Finset.sup_le
    intro s hs
    change Finsupp.degree s ≤ d-1
    have := lt_of_not_ge (fun h => mem_support_iff.mp hs (hi s h))
    omega
  exact ⟨support_nonempty.mp ⟨m,hm⟩,by omega⟩

theorem move_eval (u v : I → PowerSeries K) (P : Poly I) :
    eval v (move u P) = eval (fun i => u i + v i) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [move]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul]
    simp [move,add_comm]
end I6B
