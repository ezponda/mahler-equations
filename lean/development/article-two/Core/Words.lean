import Core.Printed
noncomputable section
namespace II109
open MvPolynomial Finset Real II105
open scoped NumberField Classical
variable {K : Type} [Field K] [CharZero K] (E : IntermediateField ℚ K)
def Small (B : ℝ) (x : K) := 0 ≤ B ∧ ∃ y : 𝓞 E, E.val (y:E) = x ∧ ∀ τ : E →+* ℂ, ‖τ (y:E)‖ ≤ B
variable {E} {x y : K} {A B : ℝ}
theorem Small.zero (h : 0 ≤ B) : Small E B 0 := ⟨h,0,by simp,by simpa using fun _ : E →+* ℂ => h⟩
theorem Small.one : Small E 1 1 := ⟨by norm_num,1,by simp,by simp⟩
theorem Small.mono (h : Small E A x) (le : A ≤ B) : Small E B x := by
  obtain ⟨a,u,e,b⟩ := h
  exact ⟨a.trans le,u,e,fun τ => (b τ).trans le⟩
theorem Small.add (h : Small E A x) (g : Small E B y) : Small E (A+B) (x+y) := by
  obtain ⟨a,u,rfl,b⟩ := h
  obtain ⟨c,v,rfl,d⟩ := g
  exact ⟨add_nonneg a c,u+v,by simp,fun τ => by
    change ‖τ ((u:E)+(v:E))‖ ≤ _
    rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (b τ) (d τ))⟩
theorem Small.mul (h : Small E A x) (g : Small E B y) : Small E (A*B) (x*y) := by
  obtain ⟨a,u,rfl,b⟩ := h
  obtain ⟨c,v,rfl,d⟩ := g
  exact ⟨mul_nonneg a c,u*v,by simp,fun τ => by
    change ‖τ ((u:E)*(v:E))‖ ≤ _
    rw [map_mul,norm_mul]; exact mul_le_mul (b τ) (d τ) (norm_nonneg _) a⟩
variable {I J : Type}
inductive Words (E : IntermediateField ℚ K) : ℕ → ℝ → MvPolynomial I K → Prop
| atom {x : K} {B : ℝ} : Small E B x → Words E 0 B (C x)
| add {n : ℕ} {A B : ℝ} {p q : MvPolynomial I K} : Words E n A p → Words E n B q → Words E n (A+B) (p+q)
| pad {n : ℕ} {A : ℝ} {p : MvPolynomial I K} : Words E n A p → Words E (n+1) A p
| var {n : ℕ} {A : ℝ} {p : MvPolynomial I K} (i : I) : Words E n A p → Words E (n+1) A (p * X i)
| mono {n : ℕ} {A B : ℝ} {p : MvPolynomial I K} : Words E n A p → A ≤ B → Words E n B p

variable {n : ℕ} {p : MvPolynomial I K}
theorem Words.pos (h : Words E n A p) : 0 ≤ A := by
  induction h with
  | atom h => exact h.1
  | add _ _ a b => exact add_nonneg a b
  | mono _ l a => exact a.trans l
  | _ => assumption
theorem Words.scale (h : Words E n A p) (b : Small E B x) : Words E n (A*B) (p*C x) := by
  induction h with
  | atom h => rw [← map_mul];exact atom (h.mul b)
  | add _ _ a c => rw [add_mul,add_mul]; exact add a c
  | pad _ a => exact pad a
  | var i _ a => rw [mul_right_comm]; exact var i a
  | mono _ l a => exact mono a (mul_le_mul_of_nonneg_right l b.1)
theorem Words.coeffs (h : Words E n A p) (m : I →₀ ℕ) : Small E A (p.coeff m) := by
  induction h generalizing m with
  | atom h => rw [coeff_C];split;exact h;exact Small.zero h.1
  | add _ _ a b => exact (a m).add (b m)
  | pad _ a => exact a m
  | mono _ l a => exact (a m).mono l
  | @var n A p i h a =>
    rw [coeff_mul_X'];split;exact a _;exact Small.zero h.pos

theorem Words.sum (s : Finset J) (f : J → MvPolynomial I K)
    (h : ∀ j ∈ s, Words E n A (f j)) : Words E n (s.card * A) (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty =>
    clear h
    simp
    induction n with
    | zero => simpa using (atom (I := I) (Small.zero (E := E) (le_refl (0:ℝ))))
    | succ _ ih => exact pad ih
  | @insert j s hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add (h _ (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

set_option maxHeartbeats 600000 in
theorem Words.step [Fintype J] (M : Matrix I J K) (b : I → K) (d : K)
    (hd : Small E B d) (hb : ∀ i, Small E B (d*b i)) (hm : ∀ i j, Small E B (d*M i j))
    (h : Words E n A p) :
    Words E n (A*((1+Fintype.card J:ℝ)*B)^n) (aeval (linearForm M b) p * C (d^n)) := by
  induction h with
  | atom h => simp only [pow_zero,mul_one,map_one,aeval_C];exact atom h
  | add _ _ a c => rw [map_add,add_mul,add_mul (aeval _ _)]; exact add a c
  | mono _ l a => exact mono a (mul_le_mul_of_nonneg_right l (pow_nonneg
      (mul_nonneg (by positivity) hd.1) _))
  | pad _ a =>
    rw [pow_succ,pow_succ,map_mul,← mul_assoc,← mul_assoc (aeval _ _)]
    exact mono (pad (a.scale hd)) (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left hd.1 (by simp)) a.pos)
  | @var n A p i _ a =>
    let z := aeval (linearForm M b) p * C (d^n)
    have e : aeval (linearForm M b) (p * X i) * C (d^(n+1)) =
        z * C (d*b i) + ∑ j, z * C (d*M i j) * X j := by
      rw [map_mul,aeval_X,pow_succ,map_mul,mul_mul_mul_comm]
      change z * (linearForm M b i * C d) = _
      rw [linearForm,add_mul,Finset.sum_mul,mul_add,Finset.mul_sum]
      congr 1
      · rw [map_mul,mul_comm (C d)]
      · apply sum_congr rfl;intro j _
        rw [map_mul]; ring
    rw [e,pow_succ,← mul_assoc]
    convert add (pad (a.scale (hb i))) (Words.sum univ (fun j => z*C (d*M i j)*X j)
      (fun j _ => var j (a.scale (hm i j)))) using 1
    simp only [card_univ];ring
