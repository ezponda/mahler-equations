import ArticleOne.I4ContactoAngleRegular
open Real Finset
open scoped Classical ENNReal
namespace I4Contacto.Angles

theorem initialWithAbscissae {p q H n : ℕ} {P Z a Y W D t loss : ℝ}
    (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    (margin : log p+2*log q ≤ P) (pz : 1 ≤ Z) (mp : P ≤ Z)
    (cap : H ≤ exp (3*Z)) (lo : 60*Z ≤ a) (high : 60*Z ≤ Y-a-W)
    (pw : 0 ≤ W) (pd : 0 ≤ D) (pt : log p ≤ t) (qt : log q ≤ t)
    (room : loss+log q ≤ 19*t)
    (large : ∀ A : Atlas p q H P (exp (20*Z)),
      (∀ i ∈ A.s, ∀ j ∈ A.s, i ≠ j →
        Separate (clipped (A.w i) P (exp (20*Z)) (a+W) (Y+D))
          (clipped (A.w j) P (exp (20*Z)) (a+W) (Y+D))) →
      (∀ i ∈ A.s, ∀ x y, region (A.w i) P (exp (20*Z)) x y → 0 < x) →
      ENNReal.ofReal ((D+a+W+2*log q)*20*n*t + (D+4*W)*t) <
        area (remainder A a Y W D t)) :
    ∃ m : ℕ, Y ≤ m*log q ∧ m*log q ≤ Y+D+a+W+log q ∧
      ∃ S : Finset ℕ, n < S.card ∧ (∀ i ∈ S, (i:ℝ)*log p ≤ a+W) ∧ ∃ θ : ↥S → ℝ,
      (∀ i, admissible H (exp (-40*Z)) (θ i)) ∧
      ∀ s : ℕ, ((∃ u v : ℕ, p^u ∣ s ∧ q^v ∣ s ∧ m*log q ≤ u*log p+v*log q+loss) ∨
        (∀ i ∈ S, p^i ∣ s)) →
      ∃ E : Finset ↥S, E.card ≤ 1 ∧ ∀ n : ℕ, s ∣ n → ∀ δ : ℝ, 0 ≤ δ → n ≤ δ*(q:ℝ)^m →
        ∀ i ∉ E, near (θ i) n δ := by
  have two : 2 ≤ exp Z := by linarith [add_one_le_exp Z]
  have sq : (H:ℝ)^2 ≤ exp (6*Z) := by
    rw [show 6*Z=3*Z+3*Z by ring,exp_add]
    nlinarith [Nat.cast_nonneg (α:=ℝ) H]
  have cost : 2*exp (-40*Z)*exp (20*Z) ≤ exp (-(2*P)) := by
    rw [mul_assoc,← exp_add]
    exact (mul_le_mul_of_nonneg_right two (exp_pos _).le).trans (by rw [← exp_add,exp_le_exp];linarith)
  have gap : 2*(exp P)^2*((H:ℝ)^2)^2 < exp (20*Z) := by
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right two (sq_nonneg _))
      (pow_le_pow_left₀ (sq_nonneg _) sq 2) (by positivity) (by positivity)) ?_
    simp only [pow_two]
    simp only [← exp_add,exp_lt_exp]
    linarith
  have ht : 2*(H:ℝ)^2 < exp (Y-a-W) :=
    lt_of_le_of_lt (mul_le_mul two sq (by positivity) (exp_pos _).le) (by rw [← exp_add,exp_lt_exp];linarith)
  obtain ⟨m,l,r,S,c,g,b⟩ := construction cop hp hq (exp_pos _) cost margin gap
    (by linarith : 0 ≤ a) (by linarith : 0 ≤ Y) pw pd pt qt
    (cap.trans_lt (exp_lt_exp.mpr (by linarith))) ht (by linarith)
    (by rw [← exp_add,one_le_exp_iff];linarith) large
  exact ⟨m,l,r,S,c,fun i hi => (g i hi).1.2,tests hp hq (fun i hi => (g i hi).1.2.trans (by linarith)) b room
    (fun i hi => (g i hi).2)⟩
theorem initial {p q H n : ℕ} {P Z a Y W D t loss : ℝ}
    (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    (margin : log p+2*log q ≤ P) (pz : 1 ≤ Z) (mp : P ≤ Z)
    (cap : H ≤ exp (3*Z)) (lo : 60*Z ≤ a) (high : 60*Z ≤ Y-a-W)
    (pw : 0 ≤ W) (pd : 0 ≤ D) (pt : log p ≤ t) (qt : log q ≤ t)
    (room : loss+log q ≤ 19*t)
    (large : ∀ A : Atlas p q H P (exp (20*Z)),
      (∀ i ∈ A.s, ∀ j ∈ A.s, i ≠ j →
        Separate (clipped (A.w i) P (exp (20*Z)) (a+W) (Y+D))
          (clipped (A.w j) P (exp (20*Z)) (a+W) (Y+D))) →
      (∀ i ∈ A.s, ∀ x y, region (A.w i) P (exp (20*Z)) x y → 0 < x) →
      ENNReal.ofReal ((D+a+W+2*log q)*20*n*t + (D+4*W)*t) <
        area (remainder A a Y W D t)) :
    ∃ m : ℕ, Y ≤ m*log q ∧ m*log q ≤ Y+D+a+W+log q ∧
      ∃ S : Finset ℕ, n < S.card ∧ ∃ θ : ↥S → ℝ,
      (∀ i, admissible H (exp (-40*Z)) (θ i)) ∧
      ∀ s : ℕ, ((∃ u v : ℕ, p^u ∣ s ∧ q^v ∣ s ∧ m*log q ≤ u*log p+v*log q+loss) ∨
        (∀ i ∈ S, p^i ∣ s)) →
      ∃ E : Finset ↥S, E.card ≤ 1 ∧ ∀ n : ℕ, s ∣ n → ∀ δ : ℝ, 0 ≤ δ → n ≤ δ*(q:ℝ)^m →
        ∀ i ∉ E, near (θ i) n δ := by
  obtain ⟨m,l,r,S,c,_,θ,rest⟩ := initialWithAbscissae cop hp hq margin pz mp cap lo high pw pd pt qt room large
  exact ⟨m,l,r,S,c,θ,rest⟩
