import Exact.PrivateEquation

/-! Uniform private elimination in one descent. The coefficient field
is K and the comparison remains uniform for every height h. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {Y : Type} [Fintype Y]

omit [Fintype Y] in
theorem degreeProd {κ : Type} (s : Finset κ) (f : κ → Form Y) {h d : ℕ}
    (b : ∀ i, Degrees h d (f i)) :
    Degrees (s.card*h) (s.card*d) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,← map_one (C (σ:=Option Y) (R:=K))];exact degreesConst _
  | @insert i t hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,Nat.succ_mul,Nat.succ_mul,mul_comm (f i)]
    exact degreesMul ih (b i)

theorem privateElimination (Y : Type) [Fintype Y] (k r d : ℕ) (hk : k = Fintype.card Y+(r+1)) :
    ∃ C : ℕ, ∀ (A : Type) [CommRing A] [Algebra K A] (z : A) (y : Y → A)
      (x : Blocks (k+1) r → A) (h : ℕ),
      (∀ i : Fin (k+1), Nonempty (PrivateEquation z y x (fun j => j.1 = i) h d)) →
      ∃ (D : Form Y) (P : Form (Blocks k r)), D ≠ 0 ∧ P ≠ 0 ∧ Degrees (C*h) C D ∧
        Degrees (C*h) C P ∧ aeval (assign z y) D * aeval (assign z (differences x)) P = 0 := by
  obtain ⟨W,w,pos,upper,unique⟩ := privateWeights (Blocks (k+1) r) d
  obtain ⟨m,_,step⟩ := oneDescent Y k r ((k+1)*d) W hk
  let l := Fintype.card (Blocks k r)*m
  let B := l*W
  let c := B*(k+1)
  let C := c+(k+1)*d*B+l
  have cc : c ≤ C := by unfold C;omega
  refine ⟨C,?_⟩
  intro A _ _ z y x h eq
  choose v F nz deg cap supp large red using fun i =>
    leadingPrivate (Classical.choice (eq i)) pos unique
  let a := fun i => aeval (assign z y) (F i)
  have piv : Pivots z y x (∏ i, a i) w (reducedBlock ((k+1)*d)) ((k+1)*h) ((k+1)*d) := by
    apply pivotProduct a (fun i => fixedOnly z y x (deg i))
    intro u bad
    unfold reducedBlock at bad
    push Not at bad
    obtain ⟨i,hi⟩ := bad
    refine ⟨i,v i,?_,large i,red i⟩
    rintro ⟨j,t⟩
    by_cases e : j = i
    · subst j;exact (cap i (i,t)).trans (hi t)
    rw [supp i (j,t) e];exact Nat.zero_le _
  obtain ⟨P,np,bp,e⟩ := step A z y x w _ _ pos upper piv
  have mul : B*((k+1)*h) ≤ C*h := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ cc
  have f := degreeProd univ F deg
  rw [card_univ,Fintype.card_fin] at f
  refine ⟨(∏ i, F i)^B,P,pow_ne_zero _ (prod_ne_zero_iff.mpr (fun i _ => nz i)),np,
    degreesRaise (degreesPow f B) ?_ ?_,degreesRaise bp mul ?_,?_⟩
  · rw [mul_comm _ B];exact mul
  · unfold C;omega
  · change l ≤ C;unfold C;omega
  · rw [map_pow,map_prod];exact e
end ArticleI
