import ArticleOne.I4ContactoGrlexCommonRows

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

def boxExponent {k r m : ℕ} (i : FirstMinorColumns k r m) : BlockExponent k (r+1) :=
  Finsupp.equivFunOnFinite.symm (fun j => (i j).val)

theorem boxExponentDegree {k r m : ℕ} (i : FirstMinorColumns k r m) :
    (boxExponent i).degree ≤ Fintype.card (Blocks k r)*m := by
  rw [Finsupp.degree_eq_sum]
  change (∑ j : Blocks k r, (i j).val) ≤ _
  calc
    _ ≤ ∑ _ : Blocks k r, m := sum_le_sum fun j _ => Nat.le_of_lt_succ (i j).isLt
    _ = _ := by simp

theorem formRenameDegrees {Y J : Type} (f : Y → J) (inj : Function.Injective f)
    {h d : ℕ} {P : Form Y} (deg : Degrees h d P) :
    Degrees h d (rename (Option.map f) P) := by
  have gi := Option.map_injective inj
  intro t ht
  rw [support_rename_of_injective gi] at ht
  obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
  have eq : Finsupp.mapDomain (Option.map f) s none = s none :=
    Finsupp.mapDomain_apply_of_injective gi s none
  simpa only [Finsupp.degree_mapDomain,eq] using deg s hs

theorem firstBoxMonomialDegrees {k r m : ℕ} (i : FirstMinorColumns k r m) :
    Degrees 0 (Fintype.card (Blocks k r)*m) (firstMinorMonomial i) := by
  have e := degreeProd univ (fun j : Blocks k r => (X (some j) : Form (Blocks k r)) ^ (i j).val)
    (h:=0) (d:=m) (fun j => degreesRaise (degreesPow (degreesVariable j) (i j).val)
      (by simp) (by simpa using Nat.le_of_lt_succ (i j).isLt))
  simpa only [card_univ,mul_zero,firstMinorMonomial,firstMinorInput,powers] using e

theorem firstBoxMonomialEval {A : Type} [CommRing A] [Algebra K A]
    {k r m : ℕ} (z : A) (x : Blocks k r → A) (i : FirstMinorColumns k r m) :
    aeval (assign z x) (firstMinorMonomial i) = firstMinorInput x i := by
  simp [firstMinorMonomial,firstMinorInput,powers,assign]

theorem grlexLeadingDegrees {Y : Type} {k h d t : ℕ}
    (a : Fin k → Form Y) (bound : ∀ i, Degrees h d (a i)) :
    Degrees ((k*t)*h) ((k*t)*d) ((∏ i, a i)^t) := by
  have p := degreeProd univ a bound
  rw [card_univ,Fintype.card_fin] at p
  convert degreesPow p t using 1 <;> ac_rfl

/-- Certificate in the polynomial ring from which the order estimate is
obtained by evaluating the two factors. -/
def GrlexMinorCertificate {Y W J : Type} {k : ℕ}
    (embed : Form W →ₐ[K] MinorRing Y J) (E : Fin k → PrivatePolynomial Y J)
    (h C : ℕ) : Prop :=
  ∃ (D : Form Y) (P : Form W), D ≠ 0 ∧ P ≠ 0 ∧
    Degrees (C*h) C D ∧ Degrees (C*h) C P ∧
      ∃ L : Fin k → MinorRing Y J,
        aeval (assign (minorZ Y J) minorSlow) D * embed P =
          ∑ i, L i * flattenGrlex (E i)

set_option maxHeartbeats 2400000 in
/-- First printed elimination, using the grlex quotients in every column. -/
theorem grlexFirstMinors (Y : Type) [Fintype Y] (r d : ℕ) :
    let k := Fintype.card Y+1
    let J := Blocks k r
    ∃ C : ℕ, ∀ h : ℕ, ∀ E : Fin k → PrivatePolynomial Y J,
      (∀ j, BlockEquation j h d (E j)) →
      GrlexMinorCertificate (aeval (assign (minorZ Y J) minorPrivate)) E h C := by
  let k := Fintype.card Y+1
  let J := Blocks k r
  let W := (d+2)^(r+2)
  let d₁ := k*W*d
  obtain ⟨m,_,more⟩ := firstMinorRowAdvantage Y r d₁ 1
  let ℓ := Fintype.card J*m
  let b := ℓ*W
  let B := k*b
  let F := FirstMinorRows Y k r d₁ ℓ (ℓ*d₁)
  let N := Fintype.card F
  let C₀ := (N+1)*B+ℓ*d₁+ℓ
  have smaller : d ≤ d₁ := Nat.le_mul_of_pos_left _ (by unfold k W; positivity)
  have bd : B*d = ℓ*d₁ := by unfold B b d₁; ac_rfl
  refine ⟨C₀,?_⟩
  intro h E rules
  obtain ⟨head,a,leading,division⟩ := printedGrlexDivision (Nat.succ_pos r) E rules
  obtain ⟨nz,div⟩ := division ℓ
  let D := (∏ i, a i)^b
  have degD : Degrees (B*h) (ℓ*d₁) D := by
    rw [← bd]
    apply grlexLeadingDegrees
    intro i
    rw [(leading i).2.1]
    exact ((rules i).2 _ (leading i).1).2.2
  have localLead (i : Fin k) : inPrivateBlock i (head i) ∧ (head i).degree ≤ d :=
    ⟨((rules i).2 _ (leading i).1).1,((rules i).2 _ (leading i).1).2.1⟩
  choose R Q identity rBd _ using fun (i : FirstMinorColumns k r m) =>
    div (boxExponent i) (boxExponentDegree i)
  have bounded (i : FirstMinorColumns k r m) :
      flattenGrlex (R i) ∈ strip (minorZ Y J) minorSlow minorPrivate (B*h) (ℓ*d₁)
        (fun v => mass (fun _ => 1) v ≤ ℓ ∧ reducedBlock d₁ v) := by
    have low := flattenGrlexStrip head localLead (R i) (rBd i)
    rw [bd] at low
    apply Submodule.span_mono _ low
    rintro u ⟨j,hj,e,he,v,⟨hv,red⟩,rfl⟩
    exact ⟨j,hj,e,he,v,⟨hv,fun i => (red i).imp (fun _ lt => lt.trans_le smaller)⟩,rfl⟩
  choose entry entryDegree represent using fun i => firstMinorRemainderMatrix (minorZ Y J)
    minorSlow minorPrivate (fun _ => (Nat.succ_pos 0)) (bounded i)
  let M : Matrix F (FirstMinorColumns k r m) (Form Empty) := fun j i => entry i j
  let e : Form Empty →ₐ[K] MinorRing Y J := aeval (assign (minorZ Y J) (fun _ : Empty => 0))
  let embed : Form J →ₐ[K] MinorRing Y J := aeval (assign (minorZ Y J) minorPrivate)
  let term (j : F) : MinorRing Y J :=
    powers minorSlow (fun i => (j.1 i).val) * powers minorPrivate (fun i => decodeBlock (j.2 i.1) i.2)
  let input : FirstMinorColumns k r m → MinorRing Y J := firstMinorInput minorPrivate
  have more' : Fintype.card F < Fintype.card (FirstMinorColumns k r m) := by
    simpa only [mul_one] using more
  have eq (i : FirstMinorColumns k r m) :
      aeval (assign (minorZ Y J) minorSlow) D * input i =
        (∑ j, e (M j i)*term j) + ∑ j, flattenGrlex (Q i j)*flattenGrlex (E j) := by
    have ev := congrArg (flattenGrlex (Y:=Y) (J:=J)) (identity i)
    rw [map_mul,map_add,map_sum,flattenGrlexC,privateMonomial,flattenGrlexMonomial,map_one,one_mul] at ev
    rw [represent i] at ev
    have ex : (⇑(boxExponent i) : J → ℕ) = fun j => (i j).val := by
      funext j
      rfl
    rw [ex] at ev
    simpa only [D,b,W,input,firstMinorInput,e,M,term,map_mul,Nat.succ_eq_add_one] using ev
  obtain ⟨t,rows,cols,pNZ,combination⟩ :=
    signedGrlexColumnIdentity e.toRingHom M more'
      (aeval (assign (minorZ Y J) minorSlow) D) input term (flattenGrlex ∘ E)
      (fun i j => flattenGrlex (Q i j)) (firstMinorColumnTest Y) eq
  let zIndex : Empty → J := fun i => i.elim
  let P : Form J := ∑ i, rename (Option.map zIndex) (descentCofactor M rows cols i) *
    firstMinorMonomial (cols i)
  have comp (A : Form Empty) : embed (rename (Option.map zIndex) A) = e A := by
    have eq : assign (minorZ Y J) minorPrivate ∘ Option.map zIndex =
        assign (minorZ Y J) (fun _ : Empty => (0 : MinorRing Y J)) := by
      funext j
      rcases j with _ | i
      · rfl
      · exact i.elim
    exact (aeval_rename _ _ _).trans (congrArg (fun z => aeval z A) eq)
  have evP : embed P = ∑ i, e.toRingHom (descentCofactor M rows cols i)*input (cols i) := by
    rw [show P = _ from rfl,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,comp,firstBoxMonomialEval]
    rfl
  have mt : t ≤ N := by
    have b := Fintype.card_le_of_injective rows rows.injective
    rw [Fintype.card_fin] at b
    exact b
  have c1 : (N+1)*B ≤ C₀ := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have c2 : ℓ*d₁ ≤ C₀ := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have c3 : ℓ ≤ C₀ := Nat.le_add_left ..
  refine ⟨D,P,nz,fun z => pNZ (by rw [← evP,z,map_zero]),?_,?_,?_⟩
  · exact degreesRaise degD (Nat.mul_le_mul_right h ((Nat.le_mul_of_pos_left _ (Nat.succ_pos N)).trans c1)) c2
  · apply degreesSum
    intro i _
    have c := descentCofactorDegrees M rows cols i (fun j i => entryDegree i j)
    rw [mul_zero] at c
    have renamed := formRenameDegrees zIndex (fun i _ _ => i.elim) c
    apply degreesRaise (degreesMul renamed (firstBoxMonomialDegrees (cols i)))
    · rw [add_zero,← mul_assoc]
      exact Nat.mul_le_mul_right h ((Nat.mul_le_mul_right B (mt.trans (Nat.le_succ N))).trans c1)
    · simpa only [zero_add] using c3
  · rw [evP]
    exact ⟨_,combination⟩

end
end I4Contacto
