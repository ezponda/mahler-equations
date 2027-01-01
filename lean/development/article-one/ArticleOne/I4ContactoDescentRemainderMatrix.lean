import ArticleOne.I4ContactoLeadingRemainders
import ArticleOne.I4ContactoPrintedDescent

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

/-- A row of private remainders with the powers of the slow variables in its coefficient. -/
abbrev PrivateRemainderRows (k r d B : ℕ) := Fin k → BlockCode r d B

private def privateRemainderValue {A : Type} [CommRing A] {k r d B : ℕ}
    (x : Blocks k r → A) (j : PrivateRemainderRows k r d B) : A :=
  powers x (fun i => decodeBlock (j i.1) i.2)

private def remainderCoefficient {Y : Type} [Fintype Y] {k r d B H D : ℕ}
    (c : RowCodes Y k r d B H D → K) (j : PrivateRemainderRows k r d B) : Form Y :=
  ∑ t : RowCodes Y k r d B H D,
    if t.2.2 = j then C (c t) *
      (X none ^ t.1.val * ∏ i : Y, X (some i) ^ (t.2.1 i).val) else 0

private theorem remainderCoefficientDegrees {Y : Type} [Fintype Y] {k r d B H D : ℕ}
    (c : RowCodes Y k r d B H D → K) (j : PrivateRemainderRows k r d B) :
    Degrees H (Fintype.card Y*D) (remainderCoefficient c j) := by
  apply degreesSum
  intro t _
  split
  · have zdeg : Degrees H 0 (X none ^ t.1.val : Form Y) := by
      exact degreesRaise (degreesPow degreesZ _) (by simpa using Nat.le_of_lt_succ t.1.isLt) (by simp)
    have ydeg : Degrees 0 (Fintype.card Y*D) (∏ i : Y, X (some i) ^ (t.2.1 i).val : Form Y) := by
      have e := degreeProd univ (fun i : Y => X (some i) ^ (t.2.1 i).val)
        (h:=0) (d:=D) (fun i => degreesRaise (degreesPow (degreesVariable i) _)
          (by simp) (by simpa using Nat.le_of_lt_succ (t.2.1 i).isLt))
      simpa only [card_univ,mul_zero] using e
    simpa only [zero_add,add_zero] using
      degreesMul (degreesConst (ι:=Y) (h:=0) (d:=0) (c t)) (degreesMul zdeg ydeg)
  · simp [Degrees]

private theorem collectRemainderCoefficients {A Y : Type} [CommRing A] [Algebra K A] [Fintype Y]
    {k r d B H D : ℕ} (z : A) (y : Y → A) (x : Blocks k r → A)
    (c : RowCodes Y k r d B H D → K) :
    (∑ t, c t • rowValue z y x t) =
      ∑ j : PrivateRemainderRows k r d B,
        aeval (assign z y) (remainderCoefficient c j)*privateRemainderValue x j := by
  simp only [remainderCoefficient,map_sum,Finset.sum_mul,apply_ite,map_zero,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_eq_single_of_mem t.2.2 (mem_univ _)]
  · simp only [ite_true, map_mul, map_pow, map_prod, aeval_C, aeval_X]
    rw [Algebra.smul_def]
    simp only [rowValue,assign,powers,privateRemainderValue,mul_assoc]
  · intro j _ ne
    exact ite_eq_right (Ne.symm ne)

theorem remainderMatrixOfStrip {A Y : Type} [CommRing A] [Algebra K A] [Fintype Y]
    {k r d B H D : ℕ} (z : A) (y : Y → A) (x : Blocks k r → A)
    {w : Blocks k r → ℕ} (hw : ∀ i, 0 < w i) {f : A}
    (mem : f ∈ strip z y x H D (fun v => mass w v ≤ B ∧ reducedBlock d v)) :
    ∃ c : PrivateRemainderRows k r d B → Form Y, (∀ j, Degrees H (Fintype.card Y*D) (c j)) ∧
      f = ∑ j, aeval (assign z y) (c j)*privateRemainderValue x j := by
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (rowCover z y x hw mem)
  exact ⟨remainderCoefficient c,remainderCoefficientDegrees c,e.symm.trans (collectRemainderCoefficients z y x c)⟩

set_option maxHeartbeats 1500000 in
/-- The actual strip of the algebraic quotient supplies the coefficient matrix
to which the signed-minor argument applies. -/
theorem signedEliminationOfStrips {A Y I : Type} [CommRing A] [Algebra K A]
    [Fintype Y] [Fintype I] {k r d B H D : ℕ} (Q : Ideal A) (z : A) (y : Y → A)
    (x : Blocks k r → A) {w : Blocks k r → ℕ} (hw : ∀ i, 0 < w i)
    (clear : A) (input : I → A)
    (ind : ∀ c : I → Form Y, (∑ i, aeval (assign z y) (c i)*input i) = 0 → ∀ i, c i = 0)
    (more : Fintype.card (PrivateRemainderRows k r d B) < Fintype.card I)
    (red : let π := Ideal.Quotient.mkₐ K Q
      ∀ i, π (clear*input i) ∈ strip (π z) (π ∘ y) (π ∘ x) H D
        (fun v => mass w v ≤ B ∧ reducedBlock d v)) :
    ∃ (M : Matrix (PrivateRemainderRows k r d B) I (Form Y)),
      (∀ j i, Degrees H (Fintype.card Y*D) (M j i)) ∧
      ∃ (t : ℕ) (rows : Fin t ↪ PrivateRemainderRows k r d B) (cols : Fin (t+1) ↪ I),
        (∀ l, Degrees (t*H) (t*(Fintype.card Y*D)) (descentCofactor M rows cols l)) ∧
        let P := ∑ l : Fin (t+1), aeval (assign z y) (descentCofactor M rows cols l)*input (cols l)
        P ≠ 0 ∧ clear*P ∈ Q := by
  let π := Ideal.Quotient.mkₐ K Q
  choose c deg relation using
    fun i => remainderMatrixOfStrip (π z) (π ∘ y) (π ∘ x) hw (red i)
  let M : Matrix (PrivateRemainderRows k r d B) I (Form Y) := fun j i => c i j
  let : Algebra (Form Y) A := (aeval (assign z y) : Form Y →ₐ[K] A).toRingHom.toAlgebra
  have congruence (i : I) :
      clear*input i-∑ j, (M j i) • privateRemainderValue x j ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (clear*input i-∑ j, (M j i) • privateRemainderValue x j) = 0
    rw [map_sub,map_sum,sub_eq_zero,relation i]
    apply sum_congr rfl
    intro j _
    change _ = π (aeval (assign z y) (M j i)*privateRemainderValue x j)
    rw [map_mul,assignMap]
    congr 1
    simp [privateRemainderValue,powers]
  have li : LinearIndependent (Form Y) input := Fintype.linearIndependent_iff.mpr fun f e =>
    ind f (by simpa only [Algebra.smul_def,RingHom.algebraMap_toAlgebra,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom] using e)
  obtain ⟨t,rows,cols,h⟩ :=
    minorEliminationFromRemainders M more Q clear input (privateRemainderValue x) li congruence
  exact ⟨M,fun j i => deg i j,t,rows,cols,
    fun l => descentCofactorDegrees M rows cols l (fun j i => deg i j),h⟩

end
end I4Contacto
