import ArticleOne.I4ContactoDescentRemainderMatrix
import Exact.FreeBlock

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

/-- In the first printed case, slow exponents belong to the rows. -/
abbrev FirstMinorRows (Y : Type) (k r d B D : ℕ) :=
  (Y → Fin (D+1)) × PrivateRemainderRows k r d B

theorem firstMinorRowAdvantage (Y : Type) [Fintype Y] (r d W : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      let k := Fintype.card Y+1
      let B := Fintype.card (Blocks k r)*m*W
      Fintype.card (FirstMinorRows Y k r d B (B*d)) <
        Fintype.card (Blocks k r → Fin (m+1)) := by
  let a := Fintype.card Y
  let k := a+1
  let R := k*(r+1)
  let C := (R*W*d+1)^a * (((r+1)*d)^k * (R*W+1)^(k*r))
  let m := C+1
  refine ⟨m,by unfold m; omega,?_⟩
  let B := R*m*W
  have cap : B+1 ≤ (R*W+1)*(m+1) := by unfold B; nlinarith
  have slow : B*d+1 ≤ (R*W*d+1)*(m+1) := by unfold B; nlinarith [Nat.zero_le (R*W*d)]
  have ex : R = a+k*r+1 := by unfold R k; ring
  change Fintype.card (FirstMinorRows Y k r d (Fintype.card (Blocks k r)*m*W)
    (Fintype.card (Blocks k r)*m*W*d)) < Fintype.card (Blocks k r → Fin (m+1))
  simp only [FirstMinorRows,PrivateRemainderRows,BlockCode,Blocks,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,← mul_assoc (r+1) d,mul_pow,← pow_mul,mul_comm r k]
  rw [← mul_pow (r+1) d]
  change (B*d+1)^a * (((r+1)*d)^k * (B+1)^(k*r)) < (m+1)^R
  calc
    _ ≤ ((R*W*d+1)*(m+1))^a * (((r+1)*d)^k * ((R*W+1)*(m+1))^(k*r)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left slow _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap _))
    _ = C*(m+1)^(a+k*r) := by simp only [C,mul_pow,pow_add]; ring
    _ < (m+1)*(m+1)^(a+k*r) :=
      Nat.mul_lt_mul_of_pos_right (by unfold m; omega) (by positivity)
    _ = (m+1)^R := by rw [ex,pow_succ,mul_comm]

/-- Collect the strip into the first printed matrix, with coefficients in K[z]. -/
theorem firstMinorRemainderMatrix {A Y : Type} [CommRing A] [Algebra K A] [Fintype Y]
    {k r d B H D : ℕ} (z : A) (y : Y → A) (x : Blocks k r → A)
    {w : Blocks k r → ℕ} (hw : ∀ i, 0 < w i) {f : A}
    (mem : f ∈ strip z y x H D (fun v => mass w v ≤ B ∧ reducedBlock d v)) :
    ∃ c : FirstMinorRows Y k r d B D → Form Empty, (∀ j, Degrees H 0 (c j)) ∧
      f = ∑ j : FirstMinorRows Y k r d B D,
        aeval (assign z (fun _ : Empty => (0:A))) (c j) *
          (powers y (fun i => (j.1 i).val) * powers x (fun i => decodeBlock (j.2 i.1) i.2)) := by
  obtain ⟨c,e⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (rowCover z y x hw mem)
  let coef (j : FirstMinorRows Y k r d B D) : Form Empty :=
    ∑ n : Fin (H+1), bare (c (n,j)) n.val
  refine ⟨coef,fun j => ?_,e.symm.trans ?_⟩
  · apply degreesSum
    intro n _
    exact degreesRaise (degreesMul (degreesConst (h:=0) (d:=0) _)
      (degreesPow degreesZ n.val)) (by simpa using Nat.le_of_lt_succ n.isLt) (by simp)
  · change (∑ t : Fin (H+1) × FirstMinorRows Y k r d B D, c t • rowValue z y x t) = _
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    apply sum_congr rfl
    intro j _
    rw [show coef j = _ from rfl,map_sum,sum_mul]
    apply sum_congr rfl
    intro n _
    rw [Algebra.smul_def]
    simp [rowValue,bare,assign,powers,mul_assoc]

set_option maxHeartbeats 1500000 in
/-- In the first printed case the signed coefficients use only the variable z. -/
theorem signedFirstEliminationOfStrips {A Y I : Type} [CommRing A] [Algebra K A]
    [Fintype Y] [Fintype I] {k r d B H D : ℕ} (Q : Ideal A) (z : A) (y : Y → A)
    (x : Blocks k r → A) {w : Blocks k r → ℕ} (hw : ∀ i, 0 < w i)
    (clear : A) (input : I → A)
    (ind : let _ := (aeval (assign z (fun _ : Empty => 0)) : Form Empty →ₐ[K] A).toRingHom.toAlgebra
      LinearIndependent (Form Empty) input)
    (more : Fintype.card (FirstMinorRows Y k r d B D) < Fintype.card I)
    (red : let π := Ideal.Quotient.mkₐ K Q
      ∀ i, π (clear*input i) ∈ strip (π z) (π ∘ y) (π ∘ x) H D
        (fun v => mass w v ≤ B ∧ reducedBlock d v)) :
    ∃ (M : Matrix (FirstMinorRows Y k r d B D) I (Form Empty)),
      (∀ j i, Degrees H 0 (M j i)) ∧
      ∃ (t : ℕ) (rows : Fin t ↪ FirstMinorRows Y k r d B D) (cols : Fin (t+1) ↪ I),
        (∀ l, Degrees (t*H) 0 (descentCofactor M rows cols l)) ∧
        let P := ∑ l : Fin (t+1),
          aeval (assign z (fun _ : Empty => 0)) (descentCofactor M rows cols l)*input (cols l)
        P ≠ 0 ∧ clear*P ∈ Q := by
  let π := Ideal.Quotient.mkₐ K Q
  choose c deg relation using
    fun i => firstMinorRemainderMatrix (π z) (π ∘ y) (π ∘ x) hw (red i)
  let M : Matrix (FirstMinorRows Y k r d B D) I (Form Empty) := fun j i => c i j
  let rows (j : FirstMinorRows Y k r d B D) :=
    powers y (fun i => (j.1 i).val) * powers x (fun i => decodeBlock (j.2 i.1) i.2)
  let : Algebra (Form Empty) A :=
    (aeval (assign z (fun _ : Empty => 0)) : Form Empty →ₐ[K] A).toRingHom.toAlgebra
  have congruence (i : I) : clear*input i-∑ j, (M j i) • rows j ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (clear*input i-∑ j, (M j i) • rows j) = 0
    rw [map_sub,map_sum,sub_eq_zero,relation i]
    apply sum_congr rfl
    intro j _
    change _ = π (aeval (assign z (fun _ : Empty => 0)) (M j i)*rows j)
    rw [map_mul,assignMap]
    have empty : π ∘ (fun _ : Empty => (0:A)) = (fun _ : Empty => 0) := by
      funext a
      exact a.elim
    rw [empty]
    congr 1
    simp [rows,powers]
  obtain ⟨t,r,c,h⟩ :=
    minorEliminationFromRemainders M more Q clear input rows ind congruence
  exact ⟨M,fun j i => deg i j,t,r,c,fun l => by
    simpa only [mul_zero] using descentCofactorDegrees M r c l (fun j i => deg i j),h⟩

end
end I4Contacto
