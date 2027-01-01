import Lattices.Direction

/-! From normalized prefix tests and coefficient asymptotics to algebraic
independence. Inputs specify actual sequence estimates, not nonvanishing
of a polynomial, independence of any finite value or any specialization. -/
noncomputable section
namespace ShortB
open scoped Classical
open MvPolynomial Filter Topology
variable {ι E : Type} [Fintype ι] [Field E] [Algebra E ℂ]

/-- First variation proved by polynomial induction. The scale may be complex. -/
theorem first_variation {x : ι → ℂ} {a : ℕ → ι → ℂ} {v : ι → E} {t : ℕ → ℂ}
    (ht : Tendsto t atTop (𝓝 0)) (hn : ∀ k, t k ≠ 0)
    (h : ∀ i, Tendsto (fun k => (a k i - x i) / t k)
      atTop (𝓝 (algebraMap E ℂ (v i))))
    (P : MvPolynomial ι E) :
    Tendsto (fun k => (aeval (a k) P - aeval x P) / t k) atTop
      (𝓝 (aeval x (dir v P))) := by
  have ha (i : ι) : Tendsto (fun k => a k i) atTop (𝓝 (x i)) := by
    have e := ((h i).mul ht).add (tendsto_const_nhds (x := x i))
    simpa only [div_mul_cancel₀ _ (hn _),mul_zero,zero_add,sub_add_cancel] using e
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C,sub_self,zero_div,dir,pderiv_C,smul_zero,Finset.sum_const_zero,map_zero]
    exact tendsto_const_nhds
  | add p q hp hq =>
    have e : dir v (p+q) = dir v p + dir v q := by
      simp only [dir,map_add,smul_add,Finset.sum_add_distrib]
    simp only [e,map_add,add_sub_add_comm,add_div]
    exact hp.add hq
  | mul_X p i ih =>
    simp only [dir_mul_X,map_add,map_mul,aeval_X,Algebra.smul_def,AlgHom.commutes]
    rw [mul_comm (algebraMap E ℂ (v i))]
    apply ((ih.mul (ha i)).add ((tendsto_const_nhds (x := aeval x p)).mul (h i))).congr'
    filter_upwards with k
    ring

/-- Add back the lower powers in the removed series. -/
def strip (a : ι → ℂ) (v : ℕ → ι → E) (t : ℂ) : ℕ → ι → ℂ
  | 0 => a
  | d+1 => line (strip a v t d) (v d) (t^d)

theorem strip_eq (a : ι → ℂ) (v : ℕ → ι → E) (t : ℂ) (P : MvPolynomial ι E)
    (d : ℕ) (h : ∀ l < d, dir (v l) P = 0) :
    aeval (strip a v t d) P = aeval a P := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [strip,invariant (h d (by omega))]
    apply ih
    intro l hl
    exact h l (by omega)

/-- A recurring pattern supplies the sequence, scale and two checkable limits.
The gap is the eventual escape from each fixed closed positive annulus. -/
structure Trace (x : ι → ℂ) (v : ℕ → ι → E) where
  a : ℕ → ι → ℂ
  t : ℕ → ℂ
  nz : ∀ k, t k ≠ 0
  small : Tendsto t atTop (𝓝 0)
  response : ∀ d : ℕ, 0 < d → ∀ i, Tendsto
    (fun k => (strip (a k) v (t k) d i - x i) / (-(t k)^d))
      atTop (𝓝 (algebraMap E ℂ (v d i)))
  gap : ∀ (P : MvPolynomial ι E) (d : ℕ), 0 < d → ∀ l u : ℝ, 0 < l →
    ∀ᶠ k in atTop, ‖aeval (a k) P / (-(t k)^d)‖ < l ∨
      u < ‖aeval (a k) P / (-(t k)^d)‖

theorem Trace.eliminate {x : ι → ℂ} {v : ℕ → ι → E} (T : Trace x v)
    {P : MvPolynomial ι E} (hz : aeval x P = 0)
    {d : ℕ} (hd : 0 < d) (h : ∀ l < d, dir (v l) P = 0) :
    aeval x (dir (v d) P) = 0 := by
  have sm : Tendsto (fun k => -(T.t k)^d) atTop (𝓝 0) := by
    simpa only [zero_pow hd.ne',neg_zero] using (T.small.pow d).neg
  have lim := first_variation sm (fun k => neg_ne_zero.mpr (pow_ne_zero _ (T.nz k)))
    (T.response d hd) P
  simp only [strip_eq _ _ _ _ d h,hz,sub_zero] at lim
  by_contra ne
  let c := ‖aeval x (dir (v d) P)‖
  have hc : 0 < c := norm_pos_iff.mpr ne
  obtain ⟨k,lo,hi,out⟩ := ((lim.norm.eventually_const_lt (show c/2 < c by linarith)).and
    ((lim.norm.eventually_lt_const (show c < c+1 by linarith)).and
      (T.gap P d hd (c/2) (c+1) (by linarith)))).exists
  exact out.elim (not_lt.mpr lo.le) (not_lt.mpr hi.le)

theorem transfer [CharZero E] {x : ι → ℂ} {g : ι → ℕ → E}
    (li : LinearIndependent E g) (zero : ∀ i, g i 0 = 0)
    (cover : ∀ j, ∃ J : Set ι, j ∈ J ∧ Nonempty (Trace x (row g J))) :
    AlgebraicIndependent E x := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hn
  have bad : ∃ n : ℕ, ∃ P : MvPolynomial ι E,
      aeval x P = 0 ∧ P ≠ 0 ∧ P.totalDegree = n := ⟨_,Q,hQ,hn,rfl⟩
  obtain ⟨P,hp,np,deg⟩ := Nat.find_spec bad
  have dp : 0 < P.totalDegree := by
    by_contra! h
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [e,aeval_C] at hp
    apply np
    rw [e,(map_eq_zero (algebraMap E ℂ)).mp hp,map_zero]
  obtain ⟨i,hi⟩ := some_partial dp
  obtain ⟨J,hj,⟨T⟩⟩ := cover i
  have act := active_row li hi hj
  let d := Nat.find act
  have nd : dir (row g J d) P ≠ 0 := Nat.find_spec act
  have pd : 0 < d := by
    by_contra! h
    apply nd
    simp [Nat.eq_zero_of_le_zero h,dir,row,zero]
  have earlier : ∀ l < d, dir (row g J l) P = 0 :=
    fun l hl => not_not.mp (Nat.find_min act hl)
  have e := T.eliminate hp pd earlier
  have le := Nat.find_min' bad ⟨_,e,nd,rfl⟩
  exact (not_le_of_gt (dir_degree (row g J d) dp)) (deg ▸ le)

end ShortB
