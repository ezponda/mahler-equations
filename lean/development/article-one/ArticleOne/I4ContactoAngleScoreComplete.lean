import ArticleOne.I4ContactoAngleScorePairProduct
open Real MeasureTheory Set Finset Filter
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem sampledScore_pairComparison {ι : Type} [Fintype ι] {M : ℕ} (pM : 2 ≤ M)
    (θ : ι → ℝ) (adm : ∀ i, admissible (M^3) (1/(M:ℝ)^40) (θ i))
    (small : (Fintype.card ι:ℝ)*(12/M) ≤ log (125/121))
    (j h : ℤ) (hh : h ∈ neighbours (M^2)) (k l : ℕ) :
    let μ := phaseLaw ι (M^44)
    let top := {ω | 2*(k:ℤ)-Fintype.card ι ≤ ∑ i, sampledSign θ ω i j}
    let low := {ω | 2*(l:ℤ)-Fintype.card ι ≤ ∑ i, sampledSign θ ω i (j+h)}
    μ (top ∩ low) ≤ ENNReal.ofReal (125/121)*μ top*μ low := by
  intro μ top low
  let U := M^44
  have pU : 0 < U := Nat.pow_pos (by omega)
  let a (i : ι) (u : Fin U) := (j:ℝ)*(((u.val+1:ℕ):ℝ)*θ i)
  let b (i : ι) (u : Fin U) := (h:ℝ)*(((u.val+1:ℕ):ℝ)*θ i)
  let V (k : ℕ) := univ.filter (fun v : ι → Bool => k ≤ (positiveBits v).card)
  have assoc (i : ι) (u : Fin U) :
      a i u+b i u = ((j+h:ℤ):ℝ)*(((u.val+1:ℕ):ℝ)*θ i) := by
    unfold a b
    push_cast
    ring
  have ev (j' : ℤ) (k' : ℕ) (s : ι → Fin U → ℝ)
      (hs : ∀ i u, s i u = (j':ℝ)*(((u.val+1:ℕ):ℝ)*θ i)) :
      {ω : ι → PhaseSample U | 2*(k':ℤ)-Fintype.card ι ≤ ∑ i, sampledSign θ ω i j'} =
        {ω | (fun i => sampleCoordinate (s i) (ω i)) ∈ V k'} := by
    ext ω
    let bits (i : ι) := sampleCoordinate (s i) (ω i)
    have same (i : ι) : sampledSign θ ω i j' = bitSign (bits i) := by
      unfold bits sampleCoordinate sampledSign sampledPhase sampledAngle
      rw [hs,bitSign_scoreBit]
    change (2*(k':ℤ)-Fintype.card ι ≤ ∑ i, sampledSign θ ω i j') ↔ bits ∈ V k'
    rw [show bits ∈ V k' ↔ k' ≤ (positiveBits bits).card from mem_filter_univ bits]
    simp only [same,scoreFromBits]
    omega
  have topEq := ev j k a (fun _ _ => rfl)
  have lowEq := ev (j+h) l (fun i u => a i u + b i u) assoc
  have h₀ := (mem_neighbours.mp hh).1
  have h₁ : h.natAbs ≤ M^2 := by
    have z := (mem_neighbours.mp hh).2
    rw [← Int.natCast_natAbs] at z
    exact_mod_cast z
  have y := phaseLaw_pairEvent pU a b (V k) (V l)
    (fun i x y => atomPair_bound pM (adm i) j h h₀ h₁ x y)
  have z := pairPowerBudget (M:=M) (n:=Fintype.card ι) (by omega) small
  have topMeasure := phaseLaw_bitEvent pU a (V k)
  have lowMeasure := phaseLaw_bitEvent pU (fun i u => a i u+b i u) (V l)
  dsimp only [μ,top,low]
  rw [topEq,lowEq,topMeasure,lowMeasure]
  exact y.trans ((mul_le_mul' le_rfl z).trans_eq (by ring))

theorem scoreSamplingPrinciple {d : ℕ} (pd : 0 < d) : ScoreSamplingPrinciple d := by
  unfold ScoreSamplingPrinciple
  let n₀ := (2:ℝ)*10^10*(d:ℝ)^2
  have pC : 0 < log ((125:ℝ)/121) := log_pos (by norm_num)
  have tiny := eventualSmallLogs 1 0 (12*n₀) 12 (log (125/121)) pC
  filter_upwards [tiny,eventually_ge_atTop (2:ℕ)] with M tiny pM
  intro T θ card adm
  let n := Fintype.card ↥T
  let μ := phaseLaw ↥T (M^44)
  have nc : n = scoreCount M d := by unfold n;simpa only [Fintype.card_coe] using card
  obtain ⟨k,kl,above,below⟩ := scoreQuantile pM pd
  rw [← nc] at above below
  have p : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have m1 : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have small : (n:ℝ)*(12/M) ≤ log (125/121) := by
    have eq : scoreCount M d = ⌈n₀*log M⌉₊ := by
      unfold scoreCount n₀
      rw [log_pow]
      congr 1
      push_cast
      ring
    have ce := Nat.ceil_lt_add_one (show 0 ≤ n₀*log M by unfold n₀; positivity)
    rw [nc,eq,← mul_div_assoc,div_le_iff₀ p]
    nlinarith only [ce,tiny]
  let z : ℤ := 2*(k:ℤ)-n
  have ez₁ : z+2*(d:ℤ) = 2*((k+d:ℕ):ℤ)-n := by unfold z; push_cast; ring
  have ez₂ : z-2*(d:ℤ) = 2*((k-d:ℕ):ℤ)-n := by
    unfold z
    rw [Nat.cast_sub (by omega)]
    ring
  have pU : 0 < M^44 := Nat.pow_pos (by omega)
  refine ⟨z,fun j => ?_,fun j h hh => ?_⟩
  · rw [ez₁,sampledScore_binomial pU]
    exact ENNReal.ofReal_le_ofReal above
  · rw [ez₁,ez₂]
    refine (sampledScore_pairComparison pM θ adm small j h hh (k+d) (k-d)).trans ?_
    rw [sampledScore_binomial pU,sampledScore_binomial pU]
    have up := (binomialTail_anti n (show k-d ≤ k+d by omega)).trans below
    have a₀ := ENNReal.ofReal_le_ofReal up
    have b₀ := ENNReal.ofReal_le_ofReal below
    refine (mul_le_mul' (mul_le_mul' le_rfl a₀) b₀).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 125/121),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [p.ne']
    <;> ring
