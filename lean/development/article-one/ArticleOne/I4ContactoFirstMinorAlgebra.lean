import ArticleOne.I4ContactoPrintedFirstRows
import ArticleOne.I4ContactoPrintedDifferenceStep

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

/-- The box of private monomials, all of total degree at most the same cutoff. -/
abbrev FirstMinorColumns (k r m : ℕ) := Blocks k r → Fin (m+1)

def firstMinorInput {A : Type} [CommRing A] {k r m : ℕ}
    (x : Blocks k r → A) (i : FirstMinorColumns k r m) : A :=
  powers x (fun j => (i j).val)

private def firstZIndex {X : Type} : Option Empty → Option X := fun _ => none

private theorem firstZIndex_injective {X : Type} : Function.Injective (firstZIndex (X:=X)) :=
  fun i j _ => Subsingleton.elim i j

private theorem firstZDegrees {X : Type} {h : ℕ} {P : Form Empty} (deg : Degrees h 0 P) :
    Degrees h 0 (rename (firstZIndex (X:=X)) P) := by
  intro t ht
  rw [support_rename_of_injective firstZIndex_injective] at ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  have v : Finsupp.mapDomain (firstZIndex (X:=X)) s none = s none := by
    conv_lhs => rw [Finsupp.unique_single s]
    simp [Finsupp.mapDomain_single,firstZIndex]
    congr 1
  simpa only [Finsupp.degree_mapDomain,v] using deg s hs

private theorem firstZEval {A X : Type} [CommRing A] [Algebra K A]
    (z : A) (x : X → A) (F : Form Empty) :
    aeval (assign z x) (rename (firstZIndex (X:=X)) F) =
      aeval (assign z (fun _ : Empty => (0:A))) F := by
  rw [aeval_rename]
  have e : assign z x ∘ firstZIndex = assign z (fun _ : Empty => (0:A)) := by
    funext i
    cases i with
    | none => rfl
    | some i => exact i.elim
  rw [e]

def firstMinorMonomial {k r m : ℕ} (i : FirstMinorColumns k r m) : Form (Blocks k r) :=
  firstMinorInput (fun j => X (some j)) i

private theorem firstMinorMonomialDegrees {k r m : ℕ} (i : FirstMinorColumns k r m) :
    Degrees 0 (Fintype.card (Blocks k r)*m) (firstMinorMonomial i) := by
  have e := degreeProd univ (fun j : Blocks k r => (X (some j) : Form (Blocks k r)) ^ (i j).val)
    (h:=0) (d:=m) (fun j => degreesRaise (degreesPow (degreesVariable j) (i j).val)
      (by simp) (by simpa using Nat.le_of_lt_succ (i j).isLt))
  simpa only [card_univ,mul_zero,firstMinorMonomial,firstMinorInput,powers] using e

private theorem firstMinorMonomialEval {A : Type} [CommRing A] [Algebra K A]
    {k r m : ℕ} (z : A) (x : Blocks k r → A) (i : FirstMinorColumns k r m) :
    aeval (assign z x) (firstMinorMonomial i) = firstMinorInput x i := by
  simp [firstMinorMonomial,firstMinorInput,powers,assign]

private theorem independentOfFirstMinorRelations {A I : Type} [CommRing A] [Algebra K A] [Fintype I]
    (z : A) (input : I → A)
    (test : ∀ c : I → Form Empty,
      (∑ i, aeval (assign z (fun _ : Empty => 0)) (c i)*input i) = 0 → ∀ i, c i = 0) :
    let _ := (aeval (assign z (fun _ : Empty => 0)) : Form Empty →ₐ[K] A).toRingHom.toAlgebra
    LinearIndependent (Form Empty) input := by
  let : Algebra (Form Empty) A :=
    (aeval (assign z (fun _ : Empty => 0)) : Form Empty →ₐ[K] A).toRingHom.toAlgebra
  exact Fintype.linearIndependent_iff.mpr fun c e =>
    test c (by simpa only [Algebra.smul_def,RingHom.algebraMap_toAlgebra,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using e)

set_option maxHeartbeats 1500000 in
/-- First printed minor descent in a polynomial quotient. The box and degree
constant are chosen before the equations and their z-degree. -/
theorem signedFirstDescentInAlgebra (Y : Type) [Fintype Y] (r d : ℕ) :
    let k := Fintype.card Y+1
    ∃ (m C : ℕ), 0 < m ∧ ∀ (A : Type) [CommRing A] [Algebra K A]
      (z : A) (y : Y → A) (x : Blocks k r → A) (h : ℕ) (Q : Ideal A),
      (let π := Ideal.Quotient.mkₐ K Q
        ∀ j : Fin k, Nonempty (PrivateEquation (π z) (π ∘ y) (π ∘ x) (fun i => i.1 = j) h d)) →
      (∀ c : FirstMinorColumns k r m → Form Empty,
        (∑ i, aeval (assign z (fun _ : Empty => 0)) (c i)*firstMinorInput x i) = 0 →
          ∀ i, c i = 0) →
      ∃ (D : Form Y) (P : Form (Blocks k r)),
        D ≠ 0 ∧ P ≠ 0 ∧ Degrees (C*h) C D ∧ Degrees (C*h) C P ∧
        aeval (assign z y) D * aeval (assign z x) P ∈ Q := by
  let k := Fintype.card Y+1
  obtain ⟨W,w,positive,upper,unique⟩ := privateWeights (Blocks k r) d
  obtain ⟨m,pm,more⟩ := firstMinorRowAdvantage Y r (k*d) W
  let l := Fintype.card (Blocks k r)*m
  let B := l*W
  let R := Fintype.card (FirstMinorRows Y k r (k*d) B (B*(k*d)))
  let C := (R+1)*(B*k)+B*(k*d)+l
  refine ⟨m,C,pm,?_⟩
  intro A _ _ z y x h Q eq ind
  let π := Ideal.Quotient.mkₐ K Q
  obtain ⟨leading,F,nz,cap,pivots⟩ := privateDivisionExactLeading (π z) (π ∘ y) (π ∘ x)
    w positive unique eq
  let D := (∏ i, F i)^B
  have denomNZ : D ≠ 0 := pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => (nz i).1)
  let a := aeval (assign z y) D
  have clear : π a = (∏ i, aeval (assign (π z) (π ∘ y)) (F i))^B := by
    exact (assignMap π z y D).trans (by simp only [D,map_pow,map_prod])
  have support (i : FirstMinorColumns k r m) :
      π (a*firstMinorInput x i) ∈ strip (π z) (π ∘ y) (π ∘ x)
        (B*(k*h)) (B*(k*d)) (fun v => mass w v ≤ B ∧ reducedBlock (k*d) v) := by
    have small : mass w (fun j => (i j).val) ≤ B := by
      unfold mass B l
      calc
        _ ≤ ∑ j : Blocks k r, m*W := sum_le_sum fun j _ =>
          (Nat.mul_le_mul (upper j) (Nat.le_of_lt_succ (i j).isLt)).trans_eq (Nat.mul_comm W m)
        _ = _ := by simp [Nat.mul_assoc]
    have red := leadingRemainderOfMonomial pivots small
    rw [map_mul,clear]
    have compat : π (firstMinorInput x i) = firstMinorInput (π ∘ x) i := by simp [firstMinorInput,powers]
    rw [compat]
    apply (Submodule.span_mono ?_) red
    rintro g ⟨j,hj,b,hb,v,⟨hv,standard⟩,rfl⟩
    have large : d ≤ k*d := Nat.le_mul_of_pos_left _ (by unfold k; omega)
    have reduced : reducedBlock (k*d) v := by
      intro i
      obtain ⟨j,hj⟩ := avoidsLeading_reducedBlock cap standard i
      exact ⟨j,hj.trans_le large⟩
    exact ⟨j,hj,b,hb,v,⟨hv,reduced⟩,rfl⟩
  obtain ⟨M,_,t,rows,cols,bound,pNZ,ideal⟩ :=
    signedFirstEliminationOfStrips Q z y x positive a (firstMinorInput x)
      (independentOfFirstMinorRelations z (firstMinorInput x) ind) more support
  let P : Form (Blocks k r) :=
    ∑ i : Fin (t+1), rename firstZIndex (descentCofactor M rows cols i) * firstMinorMonomial (cols i)
  have pEq : aeval (assign z x) P = ∑ i, aeval (assign z (fun _ : Empty => 0))
      (descentCofactor M rows cols i) * firstMinorInput x (cols i) := by
    rw [show P = _ from rfl,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,firstZEval,firstMinorMonomialEval]
  have mt : t ≤ R := by
    have e := Fintype.card_le_of_injective rows rows.injective
    rw [Fintype.card_fin] at e
    exact e
  have c1 : (R+1)*(B*k) ≤ C := Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)
  have cb : B*k ≤ C :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos R)).trans c1
  have cp : t*(B*k) ≤ C := (Nat.mul_le_mul_right _ (mt.trans (Nat.le_succ R))).trans c1
  have c2 : B*(k*d) ≤ C :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right ..)
  have c3 : l ≤ C := Nat.le_add_left ..
  have contactD : Degrees (C*h) C D := by
    have p := degreeProd univ F (fun i => (nz i).2)
    rw [card_univ,Fintype.card_fin] at p
    have bd := degreesPow p B
    change Degrees ((k*h)*B) ((k*d)*B) D at bd
    apply degreesRaise bd
    · calc
        k*h*B = (B*k)*h := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right h cb
    · rw [mul_comm (k*d)]
      exact c2
  have contactP : Degrees (C*h) C P := by
    apply degreesSum
    intro i _
    have bd := degreesMul (firstZDegrees (X:=Blocks k r) (bound i))
      (firstMinorMonomialDegrees (cols i))
    apply degreesRaise bd
    · simp only [add_zero]
      calc
        t*(B*(k*h)) = (t*(B*k))*h := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right h cp
    · simpa only [zero_add] using c3
  exact ⟨D,P,denomNZ,fun e => pNZ (by rw [← pEq,e,map_zero]),contactD,contactP,by rwa [pEq]⟩

end
end I4Contacto
