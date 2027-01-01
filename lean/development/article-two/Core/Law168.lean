import Core.Scalar168
noncomputable section
namespace II168
open MvPolynomial
variable {J Ω E : Type} [Field Ω] [Field E] {n l : ℕ}
    (A B D : J → Ω) [hp : Fact l.Prime] [CharP Ω l]
    {I : Type} [LinearOrder I] (e : I → J × Fin n)
    (p : I → Option I)

def wire (l : ℕ) (i : I) : MvPolynomial I Ω :=
  C (A (e i).1) * X i + C (B (e i).1) * X i ^ l +
    C (D (e i).1) * (p i).elim 0 X

omit hp [CharP Ω l] [LinearOrder I] in
theorem wireEval (ι : Ω →+* E) (x : I → E) (i : I) :
    eval₂Hom ι x (wire A B D e p l i) =
    ι (A (e i).1) * x i + ι (B (e i).1) * (x i)^l +
    ι (D (e i).1) * (p i).elim 0 x := by
  unfold wire
  cases p i <;> simp

omit [LinearOrder I] in
theorem wireAdd (i : I) : II132.additive (wire A B D e p l i) := by
  intro x y
  unfold wire
  cases p i <;> simp [add_pow_char] <;> ring

omit [CharP Ω l] in
theorem axisWire (i j : I) :
    II129.axis (wire A B D e p l i) j =
    (if i = j then Polynomial.C (A (e i).1) * Polynomial.X +
      Polynomial.C (B (e i).1) * Polynomial.X ^ l else 0) +
    if p i = some j then Polynomial.C (D (e i).1) * Polynomial.X else 0 := by
  unfold II129.axis wire
  by_cases h : i = j
  · subst i
    cases p j with
    | none => simp
    | some k => by_cases hk : k = j <;> simp [hk]
  · cases p i with
    | none => simp [h,hp.out.ne_zero]
    | some k => by_cases hk : k = j <;> simp [hk,h,hp.out.ne_zero]

omit [CharP Ω l] in
theorem cap (i j : I) : (II129.axis (wire A B D e p l i) j).natDegree ≤ l := by
  rw [axisWire]
  have H (a : Ω) : (Polynomial.C a * Polynomial.X).natDegree ≤ l :=
    Polynomial.natDegree_mul_le.trans (by simpa using (show 1 ≤ l from hp.out.pos))
  apply Polynomial.natDegree_add_le _ _ |>.trans
  apply max_le
  · split
    · exact (Polynomial.natDegree_add_le _ _).trans
        (max_le (H _) (Polynomial.natDegree_mul_le.trans (by simp)))
    · simp
  · split
    · exact H _
    · simp

omit [CharP Ω l] in
theorem pivot (i : I) (ha : A (e i).1 ≠ 0) (h : p i ≠ some i) :
    (II129.axis (wire A B D e p l i) i).coeff 1 ≠ 0 := by
  rw [axisWire]
  simp [h,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,hp.out.ne_one.symm,ha]

omit [CharP Ω l] in
theorem below (i j : I) (h : i < j) (ne : p i ≠ some j) :
    (II129.axis (wire A B D e p l i) j).coeff 1 = 0 := by
  simp [axisWire,h.ne,ne]

omit [CharP Ω l] in
theorem last {K : Type} (e : Option K → J × Fin n) (p : Option K → Option (Option K))
    (h : ∀ i, p i ≠ some none) :
    LastLaw (wire A B D e p l) (A (e none).1) (B (e none).1) l := by
  classical
  intro y
  funext i
  have E : (p i).elim 0 (Pi.single none y) = (0 : Ω) := by
    cases t : p i with
    | none => rfl
    | some k =>
      have ne : k ≠ none := fun eq => h i (eq ▸ t)
      simp [ne]
  change eval₂Hom (RingHom.id Ω) (Pi.single none y) _ = _
  rw [wireEval,E]
  cases i <;> simp [hp.out.ne_zero]
end II168
