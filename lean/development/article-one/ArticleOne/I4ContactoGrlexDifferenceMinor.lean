import ArticleOne.I4ContactoGrlexFirstMinor

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

private theorem grlexDifferenceTest (Y : Type) {k r m : ℕ}
    (c : FirstMinorColumns k r m → Form Y)
    (e : (∑ i, aeval (assign (minorZ Y (Blocks (k+1) r)) minorSlow) (c i) *
      powers (differences minorPrivate) (fun j => (i j).val)) = 0) : ∀ i, c i = 0 := by
  let δ : MinorRing Y (Blocks (k+1) r) →ₐ[K] DescentPolynomialRing Y k r :=
    aeval (assign (descentZ Y k r) (Sum.elim (descentFixed k r) X))
  have mapped := congrArg δ e
  rw [map_sum,map_zero] at mapped
  apply differenceColumnTest Y c
  rw [← mapped]
  apply sum_congr rfl
  intro i _
  rw [map_mul]
  change _ = aeval (assign (descentZ Y k r) (Sum.elim (descentFixed k r) X))
    (aeval (assign (minorZ Y (Blocks (k+1) r)) minorSlow) (c i)) * _
  rw [minorSlowEval (descentZ Y k r) (descentFixed k r)
    (fun u : Blocks (k+1) r => (X u : DescentPolynomialRing Y k r)) (c i)]
  simp [δ,powers,differences,minorPrivate,assign]

private theorem grlexSlowDegrees {Y J : Type} {h d : ℕ} {P : Form Y} (deg : Degrees h d P) :
    Degrees h d (aeval (assign (minorZ Y J) minorSlow) P) := by
  have e : aeval (assign (minorZ Y J) minorSlow) = rename (Option.map Sum.inl) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i) <;> simp [assign,minorZ,minorSlow]
  rw [e]
  exact formRenameDegrees Sum.inl Sum.inl_injective deg

private theorem grlexPrivateDegrees {Y : Type} {k r m : ℕ} (u : FirstMinorColumns k r m) :
    Degrees 0 (Fintype.card (Blocks k r)*m)
      (powers (minorPrivate (Y:=Y)) (fun j => (u j).val)) := by
  have e := degreeProd univ (fun j : Blocks k r => (minorPrivate j : MinorRing Y (Blocks k r)) ^ (u j).val)
    (h:=0) (d:=m) (fun j => degreesRaise (degreesPow (degreesVariable (Sum.inr j)) (u j).val)
      (by simp) (by simpa using Nat.le_of_lt_succ (u j).isLt))
  simpa only [card_univ,mul_zero,powers] using e

theorem grlexDifferenceEval {Y A : Type} [CommRing A] [Algebra K A] {k r : ℕ}
    (z : A) (y : Y → A) (x : Blocks (k+1) r → A) (P : Form (Y ⊕ Blocks k r)) :
    aeval (assign z (Sum.elim y x)) (aeval (assign (minorZ Y (Blocks (k+1) r))
      (Sum.elim minorSlow (differences minorPrivate))) P) =
      aeval (assign z (Sum.elim y (differences x))) P := by
  have eq : (aeval (assign z (Sum.elim y x))).comp (aeval (assign (minorZ Y (Blocks (k+1) r))
      (Sum.elim minorSlow (differences minorPrivate)))) =
      aeval (assign z (Sum.elim y (differences x))) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i)
    · simp [assign,minorZ]
    · cases i <;> simp [assign,minorSlow,minorPrivate,differences]
  exact DFunLike.congr_fun eq P

set_option maxHeartbeats 2400000 in
/-- Second printed elimination. Expand the input monomials in the differences,
divide each term, and combine the expanded quotients by the signed minors. -/
theorem grlexDifferenceMinors (Y : Type) [Fintype Y] (r d : ℕ) :
    let k := r+1
    let J := Blocks (k+1) r
    ∃ C : ℕ, ∀ h : ℕ, ∀ E : Fin (k+1) → PrivatePolynomial Y J,
      (∀ j, BlockEquation j h d (E j)) →
      GrlexMinorCertificate (aeval (assign (minorZ Y J) (Sum.elim minorSlow
        (differences minorPrivate)))) E h C := by
  let k := r+1
  let J := Blocks (k+1) r
  let W := (d+2)^(r+2)
  obtain ⟨m,_,more⟩ := differenceMinorRowAdvantage r d 1
  let ℓ := Fintype.card (Blocks k r)*m
  let b := ℓ*W
  let B := (k+1)*b
  let F := PrivateRemainderRows (k+1) r d ℓ
  let N := Fintype.card F
  let S := Fintype.card Y*(B*d)
  let C₀ := ((N+1)*B+B*d)+((N+1)*S+ℓ)
  refine ⟨C₀,?_⟩
  intro h E rules
  obtain ⟨head,a,leading,division⟩ := printedGrlexDivision (Nat.succ_pos r) E rules
  obtain ⟨nz,div⟩ := division ℓ
  let D := (∏ i, a i)^b
  have degD : Degrees (B*h) (B*d) D := by
    apply grlexLeadingDegrees
    intro i
    rw [(leading i).2.1]
    exact ((rules i).2 _ (leading i).1).2.2
  have localLead (i : Fin (k+1)) : inPrivateBlock i (head i) ∧ (head i).degree ≤ d :=
    ⟨((rules i).2 _ (leading i).1).1,((rules i).2 _ (leading i).1).2.1⟩
  let expanded (i : FirstMinorColumns k r m) : MvPolynomial J K :=
    powers (differences fun u : J => (X u : MvPolynomial J K)) (fun j => (i j).val)
  choose R Q identity rBd qBd using fun (i : FirstMinorColumns k r m) =>
    grlexDivideExpanded E D div (expanded i) (differencePowerBoxDegree i)
  have bounded (i : FirstMinorColumns k r m) :
      flattenGrlex (R i) ∈ strip (minorZ Y J) minorSlow minorPrivate (B*h) (B*d)
        (fun v => mass (fun _ => 1) v ≤ ℓ ∧ reducedBlock d v) :=
    flattenGrlexStrip head localLead (R i) (rBd i)
  choose entry entryDegree represent using fun i => remainderMatrixOfStrip (minorZ Y J)
    minorSlow minorPrivate (fun _ => Nat.succ_pos 0) (bounded i)
  let M : Matrix F (FirstMinorColumns k r m) (Form Y) := fun j i => entry i j
  let e : Form Y →ₐ[K] MinorRing Y J := aeval (assign (minorZ Y J) minorSlow)
  let embed : Form (Y ⊕ Blocks k r) →ₐ[K] MinorRing Y J :=
    aeval (assign (minorZ Y J) (Sum.elim minorSlow (differences minorPrivate)))
  let term (j : F) : MinorRing Y J := powers minorPrivate (fun i => decodeBlock (j i.1) i.2)
  let input (i : FirstMinorColumns k r m) : MinorRing Y J :=
    powers (differences minorPrivate) (fun j => (i j).val)
  have more' : Fintype.card F < Fintype.card (FirstMinorColumns k r m) := by
    simpa only [mul_one] using more
  have eq (i : FirstMinorColumns k r m) :
      e D * input i = (∑ j, e (M j i)*term j) + ∑ j, flattenGrlex (Q i j)*flattenGrlex (E j) := by
    have ev := congrArg (flattenGrlex (Y:=Y) (J:=J)) (identity i)
    rw [map_mul,map_add,map_sum,flattenGrlexC] at ev
    change e D * flattenGrlex (MvPolynomial.map (C : K →+* Form Y) (expanded i)) =
      flattenGrlex (R i) + ∑ j, flattenGrlex (Q i j * E j) at ev
    have inFormula : flattenGrlex (MvPolynomial.map (C : K →+* Form Y) (expanded i)) = input i :=
      flattenDifferencePower i
    have rep : flattenGrlex (R i) = ∑ j, e (M j i)*term j := represent i
    rw [inFormula,rep] at ev
    simpa only [map_mul] using ev
  obtain ⟨t,rows,cols,pNZ,combination⟩ :=
    signedGrlexColumnIdentity e.toRingHom M more' (e D) input term (flattenGrlex ∘ E)
      (fun i j => flattenGrlex (Q i j)) (grlexDifferenceTest Y) eq
  let P : Form (Y ⊕ Blocks k r) := ∑ i, aeval (assign (minorZ Y (Blocks k r)) minorSlow)
    (descentCofactor M rows cols i) * powers minorPrivate (fun j => (cols i j).val)
  have evP : embed P = ∑ i, e.toRingHom (descentCofactor M rows cols i)*input (cols i) := by
    rw [show P = _ from rfl,map_sum]
    apply sum_congr rfl
    intro i _
    change (aeval (assign (minorZ Y J) (Sum.elim minorSlow (differences minorPrivate)))) (_ * _) = _
    rw [map_mul,minorSlowEval]
    simp [e,input,powers,minorPrivate,assign]
  have mt : t ≤ N := by
    have b := Fintype.card_le_of_injective rows rows.injective
    rw [Fintype.card_fin] at b
    exact b
  have c1 : (N+1)*B ≤ C₀ := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have c2 : B*d ≤ C₀ := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have c3 : (N+1)*S+ℓ ≤ C₀ := Nat.le_add_left ..
  refine ⟨D,P,nz,fun z => pNZ (by rw [← evP,z,map_zero]),?_,?_,?_⟩
  · exact degreesRaise degD (Nat.mul_le_mul_right h ((Nat.le_mul_of_pos_left _ (Nat.succ_pos N)).trans c1)) c2
  · apply degreesSum
    intro i _
    have c := descentCofactorDegrees M rows cols i (fun j i => entryDegree i j)
    apply degreesRaise (degreesMul (grlexSlowDegrees (J:=Blocks k r) c) (grlexPrivateDegrees (Y:=Y) (cols i)))
    · rw [add_zero,← mul_assoc]
      exact Nat.mul_le_mul_right h ((Nat.mul_le_mul_right B (mt.trans (Nat.le_succ N))).trans c1)
    · exact (Nat.add_le_add_right (Nat.mul_le_mul_right S (mt.trans (Nat.le_succ N))) ℓ).trans c3
  · rw [evP]
    exact ⟨_,combination⟩

end
end I4Contacto
