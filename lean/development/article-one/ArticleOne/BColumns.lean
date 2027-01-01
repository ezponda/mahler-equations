import ArticleOne.BCount
noncomputable section
namespace I6B.Elim
open ArticleI
open scoped Classical
variable {a r k d H l : ℕ}

abbrev Mon (m l : ℕ) := ↥((Finset.univ : Finset (Option (Fin m))).finsuppAntidiag l)

theorem mon_card (m l : ℕ) : Fintype.card (Mon m l) = (l+m).choose m := by
  rw [Fintype.card_coe,Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ,
    Fintype.card_option,Fintype.card_fin,show m+1+l-1 = l+m by omega]
  simpa using (Nat.choose_symm (show l ≤ l+m by omega)).symm

def expVec (u : Mon k l) : Fin k →₀ ℕ := u.val.some

theorem exp_sum (u : Mon k l) : u.val none + Finsupp.degree (expVec u) = l := by
  have E := (Finset.mem_finsuppAntidiag.mp u.property).1
  rw [Fintype.sum_option] at E
  unfold expVec
  change u.val none + u.val.some.sum (fun _ x => x) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]
  exact E

theorem exp_inj : Function.Injective (expVec (k := k) (l := l)) := by
  intro u v e
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  cases i with
  | none => exact Nat.add_right_cancel (show u.val none + Finsupp.degree (expVec v) =
      v.val none + Finsupp.degree (expVec v) by rw [← e,exp_sum,e,exp_sum])
  | some i => exact DFunLike.congr_fun e i

abbrev Col (r k d H : ℕ) := Fin (H+1) × Mon (L r k) (ell r k d)
abbrev Row (a r k d H : ℕ) := Fin (2*H+1) × (Fin k → Fin d) ×
  (Fin a → Fin (k*ell r k d*d+1)) × Mon (R r k) (ell r k d)

theorem dependence (hr : 0 < r) (hd : 0 < d) (hk : k = 2*(a+r))
    (A : Col r k d H → Row a r k d H → K) :
    ∃ c : Col r k d H → K, (∃ i, c i ≠ 0) ∧ ∑ i, c i • A i = 0 := by
  have ht : Fintype.card (Row a r k d H) < Fintype.card (Col r k d H) := by
    simp only [Row,Col,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,mon_card]
    simpa only [mul_assoc] using count a r k d H hr hd hk
  have bad : ¬ LinearIndependent K A := by
    intro li
    have := li.fintype_card_le_finrank
    rw [Module.finrank_pi] at this
    exact ht.not_ge this
  obtain ⟨c,z,n⟩ := Fintype.not_linearIndependent_iff.mp bad
  exact ⟨c,n,z⟩
end I6B.Elim
