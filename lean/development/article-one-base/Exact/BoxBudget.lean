import Exact.PrimitiveCut

/-! A short period for the row test and the two ordinary periods. The
shortening J and the loss c precede the requested saving A. -/
noncomputable section
namespace ArticleI.PrimitiveBands
open scoped Classical
variable {T : Alphabet} {L : Labels} {I : Type} [Fintype I]
variable {s : Axis T} {f : I → Series} (r : PrimitiveBands s L f)

def order (L : Labels) := Finset.univ.sup fun j : L => weightOf j.val
def budget (n J : ℕ) := r.box n J * (order L+2)

include r in
omit [Fintype I] in
theorem base : 2 ≤ s.B := by
  have p := r.px
  have q := r.qy
  exact p.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem dividesBox (n J : ℕ) : s.x.val^(s.v*n) ∣ r.box n J := by
  rw [box,Axis.P,← pow_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

theorem blockDivides (n J : ℕ) : s.B^(n-(J+r.cost)) ∣ r.box n J := by
  rw [box,Axis.B,mul_pow]
  exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le _ _))
    (pow_dvd_pow _ (Nat.sub_le_sub_left (Nat.le_add_right J _) n))) _

theorem budgetLine (n J : ℕ) : r.box n J*(order L+1) ≤ r.budget n J :=
  Nat.mul_le_mul_left _ (by omega)

theorem savings (A : ℕ) : ∃ J : ℕ, ∀ n ≥ J, A*r.budget n J ≤ s.B^n := by
  let J := A*r.factor*(order L+2)
  have pay : J ≤ s.Q^J := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left r.qy J)
  refine ⟨J,fun n hn => ?_⟩
  have id : s.B^n = s.Q^J * (s.P^n * s.Q^(n-J)) := by
    rw [Axis.B,mul_pow,mul_left_comm,← pow_add,Nat.add_sub_of_le hn]
  rw [id,budget,box]
  calc
    _ = J * (s.P^n * s.Q^(n-J)) := by unfold J;ring
    _ ≤ _ := Nat.mul_le_mul_right _ pay

theorem sparseBudget (H : ℕ) :
    ∃ J c : ℕ, 0 < c ∧ ∀ n ≥ J+r.cost+H,
      r.budget n 0 ≤ c*s.B^n ∧ s.B^n/c < s.B^(n-(J+r.cost)) ∧
        r.budget n J + s.B^n/c < s.B^(n-H) := by
  obtain ⟨J,pay⟩ := r.savings (s.B^H*2)
  let c := s.B^(J+r.cost)+1+r.factor*(order L+2)
  have cp : 0 < c := by unfold c;omega
  have bp : 0 < s.B := by have := r.base;omega
  refine ⟨J,c,cp,fun n hn => ⟨?_,?_⟩⟩
  · rw [budget,box,Nat.sub_zero,← mul_pow, mul_right_comm]
    exact Nat.mul_le_mul_right _ (by unfold c;omega)
  have m : s.B^n/c < s.B^(n-(J+r.cost)) := by
    apply (Nat.div_lt_iff_lt_mul cp).mpr
    have e : s.B^n = s.B^(n-(J+r.cost))*s.B^(J+r.cost) := by
      rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [e]
    exact Nat.mul_lt_mul_of_pos_left (by unfold c;omega) (pow_pos bp _)
  refine ⟨m,?_⟩
  have le : s.B^(n-(J+r.cost)) ≤ r.budget n J :=
    (Nat.le_of_dvd (r.boxPos n J) (r.blockDivides n J)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have p := pay n (by omega)
  rw [mul_assoc,show s.B^n = s.B^H*s.B^(n-H) by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]] at p
  have t := Nat.le_of_mul_le_mul_left p (pow_pos bp H)
  omega

theorem membership (n J m : ℕ) (c : I → K)
    (test : ∀ j a, MvPowerSeries.coeff a (r.frac j c) ≠ 0 → a s.x < s.v*n →
      a s.y ≤ s.u*(n-J)+r.cost ∨ m ∣ index T a) :
    r.front n c ∈ periodTerms (r.box n J) (order L) (r.budget n J) m := by
  unfold front expression
  apply Submodule.sum_mem
  intro j _
  unfold applyOp
  apply Submodule.sum_mem
  intro a ha
  have nz := MvPolynomial.mem_support_iff.mp ha
  rw [r.cutCoeff] at nz
  split at nz
  next ax =>
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨index T a,indexPos r.ht a,j.val,?_,rfl⟩
    rcases test j a nz ax with le|dv
    · left
      have d := r.boxDiv j c nz ax le
      have z : weightOf j.val ≤ order L :=
        Finset.le_sup (f:=fun i : L => weightOf i.val) (Finset.mem_univ _)
      cases vj : j.val with
      | none =>
        change r.box n J*(order L+1) + index T a ≤ r.box n J*((order L+1)+1)
        rw [Nat.mul_succ]
        exact Nat.add_le_add_left (Nat.le_of_dvd (r.boxPos n J) ((dvd_mul_right _ _).trans d)) _
      | some v => rw [vj] at z d;exact ⟨z,d⟩
    exact Or.inr dv
  exact (nz rfl).elim
end ArticleI.PrimitiveBands
