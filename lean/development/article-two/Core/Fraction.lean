import Core.Words
noncomputable section
namespace II109
open Finset Real II105 II108
open scoped NumberField Classical
variable {K : Type} [Field K] [CharZero K] {E : IntermediateField ℚ K}
def Fr (E : IntermediateField ℚ K) (A : ℝ) (x : K) :=
  ∃ d : K, d ≠ 0 ∧ Small E (exp A) d ∧ Small E (exp A) (d*x)
variable {A B : ℝ} {x y : K}
theorem Fr.mono (h : Fr E A x) (le : A ≤ B) : Fr E B x := by
  obtain ⟨d,a,b,c⟩ := h
  exact ⟨d,a,b.mono (exp_le_exp.mpr le),c.mono (exp_le_exp.mpr le)⟩
theorem Fr.mul (h : Fr E A x) (g : Fr E B y) : Fr E (A+B) (x*y) := by
  obtain ⟨d,a,b,c⟩ := h
  obtain ⟨e,i,j,k⟩ := g
  rw [Fr,exp_add]
  exact ⟨d*e,mul_ne_zero a i,b.mul j,by rw [mul_mul_mul_comm]; exact c.mul k⟩
theorem Fr.add (h : Fr E A x) (g : Fr E B y) : Fr E (A+B+1) (x+y) := by
  obtain ⟨d,a,b,c⟩ := h
  obtain ⟨e,i,j,k⟩ := g
  have t : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [Fr,exp_add,exp_add]
  refine ⟨d*e,mul_ne_zero a i,(b.mul j).mono (le_mul_of_one_le_right (by positivity) (by linarith)),?_⟩
  rw [mul_add,mul_right_comm d e x,mul_assoc d e y]
  exact ((c.mul j).add (b.mul k)).mono (by nlinarith [mul_le_mul_of_nonneg_left t (show 0 ≤ exp A * exp B by positivity)])
theorem Fr.div (h : Fr E A x) (g : Fr E B y) (hy : y ≠ 0) : Fr E (A+B) (x/y) := by
  obtain ⟨d,a,b,c⟩ := g
  rw [div_eq_mul_inv]
  exact h.mul ⟨d*y,mul_ne_zero a hy,c,by rwa [mul_inv_cancel_right₀ hy]⟩
theorem Fr.pow (h : Fr E A x) (n : ℕ) : Fr E (n*A) (x^n) := by
  induction n with
  | zero => simp only [Nat.cast_zero,zero_mul,pow_zero,Fr,exp_zero];exact ⟨1,one_ne_zero,Small.one,by simpa using (Small.one (E := E))⟩
  | succ n ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact ih.mul h
theorem scalarFr [NumberField E] (hx : x ∈ E) : ∃ A : ℝ, 0 ≤ A ∧ Fr E A x := by
  let z : E := ⟨x,hx⟩
  obtain ⟨M,D,hm,hd,u,v⟩ := scalar z
  have dp : (1:ℝ) ≤ D := by exact_mod_cast hd
  have mp : (1:ℝ) ≤ M := by exact_mod_cast hm
  have le : (D:ℝ)*M ≤ exp (D*M) := by linarith [add_one_le_exp ((D:ℝ)*M)]
  refine ⟨D*M,by positivity,D,by exact_mod_cast (show D ≠ 0 by omega),⟨by positivity, D,by simp,?_⟩,
    by positivity,⟨(D:E)*z,v⟩,by change E.val ((D:E)*z) = _; rw [map_mul,map_natCast];rfl,?_⟩
  · intro τ
    simp
    exact (le_mul_of_one_le_right (by positivity) mp).trans le
  · intro τ
    change ‖τ ((D:E)*z)‖ ≤ _
    rw [map_mul,norm_mul,map_natCast,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (u τ) (by positivity)).trans le

theorem together {I : Type} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, Fr E A (f i)) :
    ∃ d : K, d ≠ 0 ∧ Small E (exp (s.card*A)) d ∧ ∀ i ∈ s, Small E (exp (s.card*A)) (d*f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simpa using (Small.one (E := E)),by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d,a,b,c⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨e,u,v,w⟩ := h i (mem_insert_self _ _)
    rw [card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,exp_add]
    refine ⟨d*e,mul_ne_zero a u,b.mul v,fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · rw [mul_assoc];exact b.mul w
    · rw [mul_right_comm];exact (c j hj).mul v
