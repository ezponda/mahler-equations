import Core.Main117
noncomputable section
namespace II180
open II105 II111 II112 MvPolynomial Filter Real II116 II117
open scoped NumberField Classical

def Short (V : Type) [NormedField V] (q : ℕ) (E : Type) [Field E] [NumberField E] :=
  ∀ (α : E) (σ : E →+* V) (t : ℕ → ℕ) (v : ∀ k, Fin (t k) → V),
  2 ≤ q → 0 < ‖σ α‖ → ‖σ α‖ < 1 →
  (∃ p : Polynomial ℝ, ∀ᶠ k in atTop, (t k : ℝ) ≤ p.eval (k:ℝ)) →
  ∀ (u : ℕ) (C₁ ρ : ℝ), 0 < u → 0 < C₁ → 0 < ρ →
  (Module.finrank ℚ E:ℝ)*ρ < -log ‖σ α‖ →
  (∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (t k)) (𝓞 E),
    W ≠ 0 ∧ W.totalDegree = u ∧
    (∀ m, ∀ τ : E →+* ℂ, ‖τ (W.coeff m : E)‖ ≤ exp (exp (C₁*k))) ∧
    eval₂ (σ.comp (algebraMap (𝓞 E) E)) (v k) W = 0) →
  ∃ p : Polynomial ℝ, (∀ i, 0 ≤ p.coeff i) ∧ ∀ᶠ k in atTop,
    ∃ (W : MvPolynomial (Fin (t k)) (𝓞 E)) (Q : MvPolynomial (Option (Fin (t k))) E) (d : ℕ),
    eval₂ (σ.comp (algebraMap (𝓞 E) E)) (v k) W = 0 ∧
    MvPolynomial.map (algebraMap (𝓞 E) E) W ∣ specialize (α^(q^k)) Q ∧
    Q ≠ 0 ∧ (d:ℝ) ≤ p.eval (k:ℝ) ∧ (∀ m ∈ Q.support, wt m ≤ d) ∧
    log (2+Q.degreeOf none) ≤ p.eval (k:ℝ) ∧
    (∀ m ∈ Q.support, ∃ z : ℤ, Q.coeff m = (z:E) ∧ |(z:ℝ)| ≤ exp (ρ*(q^k:ℕ))) ∧
    (Q.support.card:ℝ) ≤ exp (p.eval (k:ℝ))

theorem short (V : Type) [NormedField V] (q : ℕ) (E : Type) [Field E] [NumberField E] : Short V q E := by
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
end II180
