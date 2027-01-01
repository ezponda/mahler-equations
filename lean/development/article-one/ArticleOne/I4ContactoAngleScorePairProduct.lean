import ArticleOne.I4ContactoAngleScorePairAtom
import ArticleOne.I4ContactoAngleScoreBinomial
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem phaseLaw_pairVector {ι : Type} [Fintype ι] {U : ℕ} (pU : 0 < U)
    (a t : ι → Fin U → ℝ) (b c : ι → Bool) {P : ENNReal}
    (marginal : ∀ i, phaseAtom U (atomPair (a i) (t i) (b i) (c i)) ≤ P) :
    phaseLaw ι U {ω | (fun i => sampleCoordinate (a i) (ω i)) = b ∧
        (fun i => sampleCoordinate (fun k => a i k+t i k) (ω i)) = c} ≤ P^Fintype.card ι := by
  let : IsProbabilityMeasure (uniformMultiplier U) := uniformMultiplier_probability pU
  have : IsProbabilityMeasure (phaseAtom U) := by unfold phaseAtom; infer_instance
  let V (i : ι) := atomPair (a i) (t i) (b i) (c i)
  have e : {ω | (fun i => sampleCoordinate (a i) (ω i)) = b ∧
      (fun i => sampleCoordinate (fun k => a i k+t i k) (ω i)) = c} = Set.univ.pi V := by
    ext x
    simp [V,funext_iff,atomPair,forall_and]
  rw [e,phaseLaw,Measure.pi_pi]
  exact (prod_le_prod' fun i _ => marginal i).trans_eq (by simp)

theorem phaseLaw_pairEvent {ι : Type} [Fintype ι] {U : ℕ} (pU : 0 < U)
    (a t : ι → Fin U → ℝ) (V W : Finset (ι → Bool)) {P : ENNReal}
    (marginal : ∀ i b c, phaseAtom U (atomPair (a i) (t i) b c) ≤ P) :
    phaseLaw ι U {ω | (fun i => sampleCoordinate (a i) (ω i)) ∈ V ∧
        (fun i => sampleCoordinate (fun k => a i k+t i k) (ω i)) ∈ W} ≤
      (V.card:ENNReal)*(W.card:ENNReal)*P^Fintype.card ι := by
  let F (pair : (ι → Bool) × (ι → Bool)) : Set (ι → PhaseSample U) :=
    {ω | (fun i => sampleCoordinate (a i) (ω i)) = pair.1 ∧
      (fun i => sampleCoordinate (fun k => a i k+t i k) (ω i)) = pair.2}
  have e : {ω | (fun i => sampleCoordinate (a i) (ω i)) ∈ V ∧
      (fun i => sampleCoordinate (fun k => a i k+t i k) (ω i)) ∈ W} =
      ⋃ pair ∈ V ×ˢ W, F pair := by
    ext ω
    constructor
    · intro h
      let pair := ((fun i => sampleCoordinate (a i) (ω i)),
        (fun i => sampleCoordinate (fun k => a i k+t i k) (ω i)))
      exact mem_iUnion₂.mpr ⟨pair,mem_product.mpr (show pair.1 ∈ V ∧ pair.2 ∈ W from h),rfl,rfl⟩
    · intro h
      obtain ⟨pair,H,h₁,h₂⟩ := mem_iUnion₂.mp h
      exact ⟨h₁ ▸ (mem_product.mp H).1,h₂ ▸ (mem_product.mp H).2⟩
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans ((sum_le_sum
    (fun p _ => phaseLaw_pairVector pU a t p.1 p.2 (fun i => marginal i _ _))).trans_eq ?_)
  simp only [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul]

theorem pairPowerBudget {M n : ℕ} (pm : 0 < M) (small : (n:ℝ)*(12/M) ≤ log (125/121)) :
    (ENNReal.ofReal (1/4+3/(M:ℝ)))^n ≤
      ENNReal.ofReal (125/121)*((1/2:ENNReal)^n)*((1/2:ENNReal)^n) := by
  have p : 0 < (M:ℝ) := Nat.cast_pos.mpr pm
  have hp : (1+12/(M:ℝ))^n ≤ (exp (12/(M:ℝ)))^n :=
    pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using add_one_le_exp (12/(M:ℝ))) n
  rw [← exp_nat_mul] at hp
  have f : (1+12/(M:ℝ))^n ≤ 125/121 := hp.trans (by
    rw [← exp_log (by norm_num : (0:ℝ)<125/121)]
    exact exp_le_exp.mpr small)
  have g : (1/4+3/(M:ℝ))^n ≤ (125/121)*(1/2:ℝ)^n*(1/2:ℝ)^n := calc
    _ = ((1/2:ℝ)^n*(1/2)^n)*(1+12/(M:ℝ))^n := by
      rw [show 1/4+3/(M:ℝ)=(1/2:ℝ)*(1/2)*(1+12/(M:ℝ)) by ring,mul_pow,mul_pow]
    _ ≤ _ := (mul_le_mul_of_nonneg_left f (by positivity)).trans_eq (by ring)
  have l := ENNReal.ofReal_le_ofReal g
  have half : ENNReal.ofReal (1/2:ℝ) = (1/2:ENNReal) := by norm_num [ENNReal.ofReal_div_of_pos]
  simpa only [ENNReal.ofReal_pow (by positivity : 0 ≤ 1/4+3/(M:ℝ)),
    ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (125/121)*(1/2)^n),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 125/121),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),half] using l
