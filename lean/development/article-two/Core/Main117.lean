import Core.Bounds116
noncomputable section
namespace II117
open Real Filter Polynomial II113 II116
open scoped NumberField Classical

theorem positivePoly (p : Polynomial ℝ) :
    ∃ B : Polynomial ℝ, (∀ i, 0 ≤ B.coeff i) ∧ ∀ x : ℝ, 0 ≤ x → p.eval x ≤ B.eval x := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    obtain ⟨A,u,v⟩ := a
    obtain ⟨B,h,k⟩ := b
    exact ⟨A+B,fun i => by rw [coeff_add];exact add_nonneg (u i) (h i),
      fun x hx => by rw [eval_add,eval_add];exact add_le_add (v x hx) (k x hx)⟩
  | monomial n a =>
    refine ⟨monomial n |a|,fun i => ?_,fun x hx => ?_⟩
    · rw [coeff_monomial];split <;> simp
    · rw [eval_monomial,eval_monomial]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

theorem sizes {q R A u : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ R) (t : ℕ → ℕ)
    (ht : ∃ p : Polynomial ℝ, ∀ᶠ k in atTop, (t k:ℝ) ≤ p.eval (k:ℝ))
    {K ε : ℝ} (hk : 1 ≤ K) (he : 0 < ε) :
    ∃ p : Polynomial ℝ, (∀ i, 0 ≤ p.coeff i) ∧ ∀ᶠ k in atTop,
      let D := A*(t k+1)*u
      let n := R^k
      2*K+2+n+(D:ℝ)*t k ≤ ε*((q^k:ℕ)*n:ℝ) ∧
      ((t k*D:ℕ):ℝ) ≤ p.eval (k:ℝ) ∧
      log (2+n:ℝ) ≤ p.eval (k:ℝ) ∧ ((D^t k*n:ℕ):ℝ) ≤ exp (p.eval (k:ℝ)) := by
  obtain ⟨B,b⟩ := ht
  let L := C (A:ℝ)*(B+1)*C (u:ℝ)*B
  let U := C (2*K+3)+L
  obtain ⟨p,hp,le⟩ := positivePoly (U+C (R:ℝ)*X)
  have q1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  refine ⟨p,hp,?_⟩
  filter_upwards [b,(little U q q1).def he] with k hb h
  let D := A*(t k+1)*u
  let n := R^k
  have np : (1:ℝ) ≤ n := by exact_mod_cast (Nat.one_le_pow _ _ hr)
  have bp := (Nat.cast_nonneg (α:=ℝ) _).trans hb
  have l : (D:ℝ)*t k ≤ L.eval (k:ℝ) := by
    simp only [D,L,eval_mul,eval_C,eval_add,eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    gcongr
  have e : U.eval (k:ℝ) = 2*K+3+L.eval (k:ℝ) := by simp [U]
  have z := le k (Nat.cast_nonneg _)
  rw [eval_add,eval_mul,eval_C,eval_X,e] at z
  have r : 0 ≤ (R:ℝ)*k := by positivity
  have ln : 0 ≤ (D:ℝ)*t k := by positivity
  have en : (n:ℝ) ≤ exp ((R:ℝ)*k) := by
    unfold n
    rw [Nat.cast_pow,mul_comm,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (R:ℝ)]) _
  refine ⟨?_,?_,?_,?_⟩
  · rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos (by linarith : (0:ℝ) < q) _)] at h
    have hu := (le_abs_self _).trans h
    rw [e] at hu
    change 2*K+2+n+(D:ℝ)*t k ≤ ε*((q^k:ℕ)*n:ℝ)
    rw [Nat.cast_pow q]
    have a : 0 ≤ 2*K+2+(D:ℝ)*t k := by linarith
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) n),
      le_mul_of_one_le_right a np,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) n)]
  · change ((t k*D:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul];linarith
  · apply (log_le_iff_le_exp (by positivity)).mpr
    change 2+(n:ℝ) ≤ _
    have c := mul_le_mul_of_nonneg_right (show 3 ≤ exp 2 by linarith [add_one_le_exp 2])
      (exp_pos ((R:ℝ)*k)).le
    rw [← exp_add] at c
    exact le_trans (by linarith : 2+(n:ℝ) ≤ exp (2+R*k:ℝ)) (exp_le_exp.mpr (by linarith))
  · change ((D^t k*n:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_pow]
    have v : (D:ℝ)^t k ≤ exp (D*t k:ℝ) := by
      rw [mul_comm,exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (D:ℝ)]) _
    refine (mul_le_mul v en (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp];linarith
theorem short (q : ℕ) (E : Type) [Field E] [NumberField E] : Short q E := by
  intro α σ t v hq _ _ ht u C₁ ρ hu h₁ hr _ hw
  obtain ⟨A,K,ε,_,hk,he,f⟩ := scale α ρ hr u hu
  obtain ⟨R,hR⟩ := exists_nat_gt (exp C₁)
  have r : 1 ≤ R := by exact_mod_cast (one_le_exp h₁.le).trans hR.le
  obtain ⟨p,hp,s⟩ := sizes (A:=A) (u:=u) hq r t ht hk he
  refine ⟨p,hp,?_⟩
  filter_upwards [s,hw] with k l h
  obtain ⟨W,nz,deg,b,zero⟩ := h
  obtain ⟨slack,dt,dx,sz⟩ := l
  have g : 0 < q^k := by positivity
  have upper (m) (τ : E →+* ℂ) : ‖τ (W.coeff m:E)‖ ≤ exp (R^k:ℕ) := by
    refine (b m τ).trans (exp_le_exp.mpr ?_)
    rw [mul_comm,exp_nat_mul,Nat.cast_pow]
    exact pow_le_pow_left₀ (exp_pos _).le hR.le _
  obtain ⟨Q,dv,n,card,x,z,a⟩ := f (t k) (q^k) (R^k) W (Nat.one_le_pow _ _ r) g nz deg upper slack
  exact ⟨W,Q,_,zero,dv,n,dt,z,(log_le_log (by positivity) (by gcongr)).trans dx,a,
    (Nat.cast_le (α:=ℝ) |>.mpr card).trans sz⟩

theorem arithmetic {E : Type} [Field E] [NumberField E] (q : ℕ)
    (α : E) (σ : E →+* ℂ) (t : ℕ → ℕ) (Z : (k : ℕ) → Fin (t k) → PowerSeries E) :
    II105.ArithmeticCriterion q α σ t Z :=
  criterion (short q E) α σ t Z
open II106 II107 II108
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K]
theorem main117 (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]
    [IsAlgClosure ℚ_[l] L] [IsAlgClosed K] [∀ i, Nonempty (G i)]
    (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (contact : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) → Cor312 q N F) :
    Main t N C L j α := by
  exact II113.main113 C L t N j α (short q) contact
