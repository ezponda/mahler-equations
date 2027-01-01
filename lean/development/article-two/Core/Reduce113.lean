import Core.Form112
noncomputable section
namespace II113
open II105 II111 II112 MvPolynomial Filter Real Asymptotics
open scoped NumberField Classical
variable {E : Type} [Field E] [NumberField E] {q : ℕ}

def Short (q : ℕ) (E : Type) [Field E] [NumberField E] :=
  ∀ (α : E) (σ : E →+* ℂ) (t : ℕ → ℕ) (v : ∀ k, Fin (t k) → ℂ),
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

theorem little (p : Polynomial ℝ) (r : ℝ) (hr : 1 < r) :
    (fun k : ℕ => p.eval (k:ℝ)) =o[atTop] (fun k => r^k) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simpa only [Polynomial.eval_add] using a.add b
  | monomial n a => simpa only [Polynomial.eval_monomial] using
      (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) n hr).const_mul_left a

open Polynomial in
def major (p H : Polynomial ℝ) (e c : ℝ) (a : ℕ) :=
  let t := p + p * Polynomial.C c * H
  3*(t + p * Polynomial.C c + Polynomial.C e*(p*(Polynomial.C c*H+1)*Polynomial.C (log a)) +
    Polynomial.C (e-1)*t) + Polynomial.C (log 2)

theorem enough (p H : Polynomial ℝ) {e c δ : ℝ} {a : ℕ}
    (he : 1 ≤ e) (hc : 0 ≤ c) (ha : 1 ≤ a) (hq : 2 ≤ q) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, (d:ℝ) ≤ p.eval (k:ℝ) → 0 ≤ H.eval (k:ℝ) →
      3*budget e (p.eval (k:ℝ)) c a d (H.eval (k:ℝ)) + log 2 < δ*(q^k:ℕ) := by
  have hqr : (1:ℝ) < q := by exact_mod_cast (show 1 < q from hq)
  filter_upwards [(little (major p H e c a) q hqr).def (half_pos hδ)] with k h
  intro d hd hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (pow_pos (by linarith : (0:ℝ) < q) _)] at h
  have l := (le_abs_self _).trans h
  rw [Nat.cast_pow]
  refine lt_of_le_of_lt ?_ (l.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hδ)
    (pow_pos (by linarith) k)))
  simp [major,budget]
  have la := log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast ha)
  have ep : 0 ≤ e-1 := by linarith
  have pp := (Nat.cast_nonneg (α:=ℝ) d).trans hd
  have en : 0 ≤ e := by linarith
  gcongr
theorem criterion (box : Short q E) (α : E) (σ : E →+* ℂ) (t : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (t k) → PowerSeries E) : ArithmeticCriterion q α σ t Z := by
  intro hq ha hl ht hz contact coeffs u C₁ hu hc₁ hw
  obtain ⟨F,hf,a,ha',c,hc,ts⟩ := coeffs
  let e : ℝ := Module.finrank ℚ E
  let κ := -log ‖σ α‖
  let ρ := κ/2/e
  have he : 1 ≤ e := by unfold e;exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos)
  have ep : 0 < e := by linarith
  have kp : 0 < κ := neg_pos.mpr (log_neg ha hl)
  have hr : 0 < ρ := by unfold ρ;positivity
  have hδ : e*ρ < κ := by unfold ρ;rw [mul_div_cancel₀ _ ep.ne'];linarith
  let v := fun k i => sumValue σ (σ α ^ q^k) (Z k i)
  obtain ⟨p,hp,aux⟩ := box α σ t v hq ha hl ht u C₁ ρ hu hc₁ hr hδ hw
  obtain ⟨H,hH⟩ := contact p p hp hp
  have margins := enough p H he hc.le ha' hq (sub_pos.mpr hδ)
  obtain ⟨k,⟨⟨⟨⟨w,z⟩,s⟩,o⟩,m⟩⟩ := ((((aux.and hz).and ts).and hH).and margins).exists
  obtain ⟨W,Q,d,hW,div,nz,hd,dg,dx,sh,sz⟩ := w
  have ct := o Q nz (fun r h => by simpa [wt,Finsupp.sum] using (show (wt r:ℝ) ≤ d by exact_mod_cast dg r h).trans hd) dx
  have nh : 0 ≤ H.eval (k:ℝ) := by
    obtain ⟨i,_,hi⟩ := ct
    exact (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i])).trans hi
  have hx : ‖σ α ^ q^k‖ < 1 := by rw [norm_pow];exact pow_lt_one₀ ha.le hl (by positivity)
  have eq : ‖σ α ^ q^k‖ = exp (-κ*(q^k:ℕ)) := by
    unfold κ;rw [neg_neg,mul_comm,exp_nat_mul,exp_log ha,norm_pow]
  refine exclude F (Z k) σ α (q^k) d Q W a c ρ κ _ _ hf ha' hc.le hr.le
    ((Nat.cast_nonneg d).trans hd) (fun i => z i _ hx) ((s F (Or.inl rfl)).1 _ hx σ)
    ?_ hW div dg sh sz ct eq (m d hd nh)
  intro Y hy T
  obtain ⟨b,i⟩ := (s Y hy).2 T
  exact ⟨b,fun n hn => by rw [Nat.cast_pow];exact i n hn⟩
open II106 II107 II108
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K]
theorem main113 (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]
    [IsAlgClosure ℚ_[l] L] [IsAlgClosed K] [∀ i, Nonempty (G i)]
    (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (box : ∀ (E : Type) [Field E] [NumberField E], Short q E)
    (contact : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) → Cor312 q N F) :
    Main t N C L j α := by
  exact II109.main109 C L t N j α (fun E _ _ => criterion (box E)) contact
