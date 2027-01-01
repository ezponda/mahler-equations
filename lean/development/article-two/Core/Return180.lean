import Core.Exclude180
noncomputable section
namespace II180
open Finset Real II109 II112 II111 II105 PowerSeries
open scoped NumberField Classical
variable {E I V : Type} [Field E] [NumberField E] [NormedField V] [CompleteSpace V]
variable {r : ℕ} [Fact r.Prime] [NormedAlgebra ℚ_[r] V] [IsUltrametricDist V]

open MvPolynomial Filter
def LocalCriterion {E : Type} [Field E] [NumberField E]
    (q : ℕ) (α : E) (σ : E →+* V) (t : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (t k) → PowerSeries E) : Prop :=
  2 ≤ q → 0 < ‖σ α‖ → ‖σ α‖ < 1 →
  (∃ p : Polynomial ℝ, ∀ᶠ k in atTop, (t k : ℝ) ≤ p.eval (k:ℝ)) →
  (∀ᶠ k in atTop, ∀ i (z : V), ‖z‖ < 1 →
    Summable (fun n : ℕ => ‖σ (PowerSeries.coeff n (Z k i)) * z^n‖)) →
  ContactInput t Z → CoefficientInput t Z →
  ∀ (u : ℕ) (C₁ : ℝ), 0 < u → 0 < C₁ →
    ¬ (∀ᶠ k in atTop, ∃ W : MvPolynomial (Fin (t k)) (𝓞 E),
      W ≠ 0 ∧ W.totalDegree = u ∧
      (∀ m, ∀ τ : E →+* ℂ, ‖τ (W.coeff m : E)‖ ≤ Real.exp (Real.exp (C₁*k))) ∧
      eval₂ (σ.comp (algebraMap (𝓞 E) E)) (fun i => II180.sumValue σ (σ α ^ q^k) (Z k i)) W = 0)

include r in
theorem criterion {q : ℕ} (α : E) (σ : E →+* V) (t : ℕ → ℕ)
    (Z : (k : ℕ) → Fin (t k) → PowerSeries E) : LocalCriterion q α σ t Z := by
  intro hq ha hl ht hz contact coeffs u C₁ hu hc₁ hw
  obtain ⟨F,hf,a,ha',c,hc,ts⟩ := coeffs
  let e : ℝ := Module.finrank ℚ E
  let κ := -log ‖σ α‖
  let ρ := κ/2/(e+1)
  have he : 1 ≤ e := by unfold e;exact_mod_cast (show 1 ≤ Module.finrank ℚ E from Module.finrank_pos)
  have ep : 0 < e := by linarith
  have kp : 0 < κ := neg_pos.mpr (log_neg ha hl)
  have hr : 0 < ρ := by unfold ρ;positivity
  have hδ : (e+1)*ρ < κ := by unfold ρ;rw [mul_div_cancel₀ _ (by positivity : e+1 ≠ 0)];linarith
  let v := fun k i => II180.sumValue σ (σ α ^ q^k) (Z k i)
  obtain ⟨p,hp,aux⟩ := short V q E α σ t v hq ha hl ht u C₁ ρ hu hc₁ hr (show e*ρ < κ by linarith) hw
  obtain ⟨H,hH⟩ := contact p p hp hp
  have margins := sufficient p H he hc.le ha' hq (sub_pos.mpr hδ)
  obtain ⟨k,⟨⟨⟨⟨w,z⟩,s⟩,o⟩,m⟩⟩ := ((((aux.and hz).and ts).and hH).and margins).exists
  obtain ⟨W,Q,d,hW,div,nz,hd,dg,dx,sh,sz⟩ := w
  have ct := o Q nz (fun r h => by simpa [wt,Finsupp.sum] using (show (wt r:ℝ) ≤ d by exact_mod_cast dg r h).trans hd) dx
  have nh : 0 ≤ H.eval (k:ℝ) := by
    obtain ⟨i,_,hi⟩ := ct
    exact (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i])).trans hi
  have hx : ‖σ α ^ q^k‖ < 1 := by rw [norm_pow];exact pow_lt_one₀ ha.le hl (by positivity)
  have eq : ‖σ α ^ q^k‖ = exp (-κ*(q^k:ℕ)) := by
    unfold κ;rw [neg_neg,mul_comm,exp_nat_mul,exp_log ha,norm_pow]
  refine II180.exclude (p:=r) F (Z k) σ α (q^k) d Q W a c ρ κ _ _ hf ha' hc.le hr.le
    ((Nat.cast_nonneg d).trans hd) (fun i => z i _ hx) (II180.converges (p:=r) σ _ hx F a ha' c hc.le
      (fun n => ((s F (Or.inl rfl)).2 n).2 n le_rfl))
    ?_ hW div dg sh sz ct eq (m d hd nh)
  intro Y hy T
  obtain ⟨b,i⟩ := (s Y hy).2 T
  exact ⟨b,fun n hn => by rw [Nat.cast_pow];exact i n hn⟩
end II180
