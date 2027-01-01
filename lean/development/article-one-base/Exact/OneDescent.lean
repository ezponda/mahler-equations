import Exact.Columns

/-! A single descent with z-shifts. In a quotient algebra the resulting
zero is exactly membership in the ideal, before evaluation. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {A Y : Type} [CommRing A] [Algebra K A] [Fintype Y]
set_option maxHeartbeats 650000
variable {k r h d W : ℕ}

theorem oneDescent (Y : Type) [Fintype Y] (k r d W : ℕ) (hk : k = Fintype.card Y+(r+1)) :
    ∃ m : ℕ, 0 < m ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (z : A) (y : Y → A) (x : Blocks (k+1) r → A)
      (w : Blocks (k+1) r → ℕ) (a : A) (h : ℕ),
      (∀ i, 0 < w i) → (∀ i, w i ≤ W) → Pivots z y x a w (reducedBlock d) h d →
    let l := Fintype.card (Blocks k r)*m
    let B := l*W
    ∃ P : Form (Blocks k r), P ≠ 0 ∧ Degrees (B*h) l P ∧
      a^B*aeval (assign z (differences x)) P = 0 := by
  obtain ⟨m,mp,sm⟩ := rowAdvantage Y r k d W hk
  refine ⟨m,mp,?_⟩
  intro A _ _ z y x w a h pos upper pivot l B
  let N := B*h
  let I := Columns (Blocks k r) m N
  let f (i : I) := a^B*(z^i.1.val*powers (differences x) (fun j => (i.2 j).val))
  let g := rowValue (d:=d) (B:=B) (H:=N+N) (D:=B*d) z y x
  have mem (i : I) : f i ∈ Submodule.span K (Set.range g) := by
    have low := privateProduct (z:=z) (y:=y) (x:=x) upper (fun j => (i.2 j).val)
      (fun j => Nat.le_of_lt_succ (i.2 j).isLt)
    have t := privateDivision pivot B B (lowStart (Nat.le_of_lt_succ i.1.isLt) low)
    rw [zero_add] at t
    exact rowCover z y x pos t
  obtain ⟨c,e,nz⟩ := dependence f g (sm N) mem
  refine ⟨columnPoly c,columnNonzero nz,columnDegrees c,?_⟩
  rw [columnEval,Finset.mul_sum]
  simp only [mul_smul_comm]
  refine Eq.trans (Finset.sum_congr ?_ ?_) e
  · ext i; simp
  · intro i _; rfl

theorem pivotProduct {z : A} {y : Y → A} {x : Blocks (k+1) r → A}
    {w : Blocks (k+1) r → ℕ} (a : Fin (k+1) → A)
    (fixed : ∀ i, a i ∈ strip z y x h d (· = 0))
    (localStep : ∀ v, ¬ reducedBlock d v → ∃ (i : Fin (k+1)) (m : Blocks (k+1) r → ℕ),
      m ≤ v ∧ 0 < mass w m ∧ a i*powers x m ∈ strip z y x h d (fun u => mass w u < mass w m)) :
    Pivots z y x (∏ i, a i) w (reducedBlock ((k+1)*d)) ((k+1)*h) ((k+1)*d) := by
  have prod (t : Finset (Fin (k+1))) :
      (∏ i ∈ t, a i) ∈ strip z y x (t.card*h) (t.card*d) (· = 0) := by
    induction t using Finset.induction_on with
    | empty => simp only [prod_empty,card_empty,zero_mul];exact stripOne _ _ _ rfl
    | @insert i t hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.succ_mul,mul_comm (a i)]
      exact stripMul (H:=t.card*h) (D:=t.card*d) (h:=h) (d:=d) (a:=∏ j ∈ t, a j) (b:=a i) (p:=fun v => v = 0) (q:=fun v => v = 0) (r:=fun v => v = 0) ih (fixed i) (by rintro _ rfl _ rfl; simp)
  constructor
  · simpa using prod univ
  intro v bad
  have b : ¬ reducedBlock d v := by
    intro g
    apply bad
    intro i
    obtain ⟨j,hj⟩ := g i
    exact ⟨j,hj.trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))⟩
  obtain ⟨i,m,le,pos,red⟩ := localStep v b
  refine ⟨m,le,pos,?_⟩
  have u := prod (univ.erase i)
  rw [Finset.card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,Nat.add_sub_cancel] at u
  rw [← prod_erase_mul _ _ (mem_univ i),mul_assoc,Nat.succ_mul,Nat.succ_mul]
  exact stripMul (H:=k*h) (D:=k*d) (h:=h) (d:=d) (p:=fun v => v = 0) (q:=fun v => mass w v < mass w m) (r:=fun v => mass w v < mass w m) u red (by rintro _ rfl t ht; simpa using ht)
end ArticleI
