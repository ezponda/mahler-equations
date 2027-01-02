import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4ContactoStrict
open ArticleI ArticleI.Manuscript Finset Real NumberField MvPolynomial
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {F : Type*} [NormedField F] [CompleteSpace F] {I ι : Type} [Fintype I] [Fintype ι]
    {S : Alphabet} {f : I → Series} {α : K}

theorem packingLocalHouse (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (a : ∀ i, Data S (f i)) (pack : ∀ d J, PackingSupply a ι d J) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C h₀ : ℝ, 0 < C ∧ ∀ (P : MvPolynomial I K) (h : ℝ),
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
      exp (-(C*h)) ≤ ‖eval₂Hom φ (values51 φ α f) P‖ := by
  have p := norm_pos_iff.mpr ((map_ne_zero_iff φ φ.injective).mpr nz)
  have r := neg_pos.mpr (log_neg p lt)
  obtain ⟨s,t⟩ := transfer51 hs sol li φ r (by rw [neg_neg,exp_log p]) (hasValues51 hs sol φ lt) a
  refine ⟨s,?_⟩
  intro L inst sub η kind ext u
  let e : ℝ := Module.finrank ℚ L
  let ρ := -log ‖φ α‖/(4*(e+1))
  have pe : 0 ≤ e := Nat.cast_nonneg _
  have pr : 0 < ρ := div_pos r (by positivity)
  have gap : e*ρ < -log ‖φ α‖/2 := by
    unfold ρ
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨A,pa,b⟩ := t L sub η kind ext ρ pr.le gap
  let c := density (3^Fintype.card ι)
  have cp : 0 < c := by unfold c density; positivity
  obtain ⟨d,du,fit⟩ := chooseDegree I u (show 0 ≤ e*(A+2) by positivity) (mul_pos pr cp)
  obtain ⟨J,g⟩ := b d
  obtain ⟨k,C,pk,pc,M₀,h⟩ := g J le_rfl u du c fit
  obtain ⟨start,w⟩ := windows hs sol a (pack d J) M₀
  have lk := log_nonneg pk
  have kp : 0 < k := by linarith
  refine ⟨C*k*exp 1*exp 1,exp (log k+start+3),by positivity,?_⟩
  intro P height ne deg big house
  have hp := (exp_pos _).trans_le big
  have l := (le_log_iff_exp_le hp).mpr big
  have l' : log 2 ≤ log (log (height)) := log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) start])
  have th : start ≤ ⌈log (k*height)⌉₊ := by
    rw [log_mul kp.ne' hp.ne']
    exact_mod_cast (show (start:ℝ) ≤ (⌈log k + log (height)⌉₊:ℝ) from
      le_trans (by linarith : (start:ℝ) ≤ log k+log (height)) (Nat.le_ceil _))
  have z := h.local51 pk pc (by norm_num : (0:ℝ) ≤ 1) (le_refl (0:ℝ)) w P ne deg house hp
    (by linarith [Nat.cast_nonneg (α:=ℝ) start]) l' th
  simpa only [Real.rpow_zero,one_mul,mul_one,mul_right_comm (C*k*exp 1) (height) (exp 1)] using z
theorem strictLocalHouse {b : ι → S → ℝ} (a : Family S I)
    (arith : ExternalInput.MinimalTuples)
    (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, mass (b i) ≤ 1)
    (strict : ∑ i, (1-mass (b i)) < 1) (cov : LimitCover (operatorSupport a) b)
    (li : LinearIndependent K (cl ∘ a.series)) (φ : K →+* F) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    ∃ s : Constants, ∀ (L : IntermediateField ℚ K) [NumberField L], (s : Set K) ⊆ L →
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ L η → ∀ u : ℕ,
    ∃ C h₀ : ℝ, 0 < C ∧ ∀ (P : MvPolynomial I K) (h : ℝ),
      P ≠ 0 → P.totalDegree ≤ u → h₀ ≤ h → IntegralHouse L P (exp h) →
      exp (-(C*h)) ≤ ‖eval₂Hom φ (values51 φ α a.series) P‖ :=
  packingLocalHouse a.primes (solutions a) li φ nz lt (rows a) (strictSupply a arith pb le strict cov)
