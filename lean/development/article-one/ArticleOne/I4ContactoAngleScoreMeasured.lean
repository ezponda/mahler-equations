import ArticleOne.I4ContactoAngleScoreLaw
import ArticleOne.I4ContactoAngleScoreBudget
import ArticleOne.I4ContactoAngleFaceTests
open ArticleI MeasureTheory Real Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def ScoreSamplingTails {ι : Type} [Fintype ι] (M d : ℕ) (θ : ι → ℝ) : Prop :=
  let μ := phaseLaw ι (M^44)
  let score (j : ℤ) (ω : ι → PhaseSample (M^44)) := ∑ i, sampledSign θ ω i j
  ∃ z : ℤ,
    (∀ j : ℤ, ENNReal.ofReal (9/(80*(M:ℝ)^2)) ≤ μ {ω | z+2*d ≤ score j ω}) ∧
    ∀ j : ℤ, ∀ h ∈ neighbours (M^2),
      μ ({ω | z+2*d ≤ score j ω} ∩ {ω | z-2*d ≤ score (j+h) ω}) ≤
        ENNReal.ofReal (5/(256*((M:ℝ)^2)^2))

theorem sampleMargin_numeric {M d J T : ℕ} (pM : 0 < M) {K : ℝ} (pK : 0 ≤ K)
    (bound : (T:ℝ) ≤ K*M) (room : 2400*K*d*J ≤ (M:ℝ)^3) :
    (T:ℝ)*(2*(M:ℝ)^2+1)*(8*(d*(J/(M:ℝ)^8))) ≤ 1/(100*(M:ℝ)^2) := by
  let x := (M:ℝ)
  have p : 0 < x := Nat.cast_pos.mpr pM
  have one : 1 ≤ x := by
    change (1:ℝ) ≤ M
    exact_mod_cast (show 1 ≤ M from pM)
  have h : 2*x^2+1 ≤ 3*x^2 := by nlinarith
  have b := mul_le_mul bound h (by positivity) (show 0 ≤ K*x by positivity)
  have g : (0:ℝ) ≤ 8*(d*(J/x^8)) := by positivity
  have z := mul_le_mul_of_nonneg_right b g
  have e : (K*x*(3*x^2))*(8*(d*(J/x^8))) = (24*K*d*J)/x^5 := by
    field_simp [p.ne']
    ring
  change _ ≤ 1/(100*x^2)
  rw [e] at z
  refine z.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have l := mul_le_mul_of_nonneg_right room (show 0 ≤ x^2 by positivity)
  nlinarith only [l]

theorem scoreFromPhaseLaw {ι I : Type} [Fintype ι] {S : Alphabet} {f : I → Series}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (data : ∀ i, Effective.Data S (f i))
    {M M₀ H J d : ℕ} (hm : M₀ ≤ M) (pm : 0 < M) (gh : M^2 < H) (hi : H ≤ 4^M)
    (θ : ι → ℝ) (tails : ScoreSamplingTails M d θ)
    (small : (d:ℝ)*(J/(M:ℝ)^8) ≤ 1/4) {K : ℝ}
    (pK : 0 ≤ K) (cardinal : (Fintype.card ι:ℝ) ≤ K*M) (room : 2400*K*d*J ≤ (M:ℝ)^3)
    (test : ∀ a ∈ multipleSet S H M J (Effective.support data),
      ∃ E : Finset ι, E.card ≤ 1 ∧ ∀ i ∉ E, near (θ i) a (J/(M:ℝ)^52)) :
    Effective.Available51 hs data d J M₀ (1/16) H := by
  let U := M^44
  let ρ := (J:ℝ)/(M:ℝ)^8
  let μ := phaseLaw ι U
  have pn : (M:ℝ) ≠ 0 := by exact_mod_cast pm.ne'
  have pU : 0 < U := Nat.pow_pos pm
  let : IsProbabilityMeasure μ := phaseLaw_probability pU
  obtain ⟨z,top,pair⟩ := tails
  have sampledTest (ω : ι → PhaseSample U) (n) (hn : n ∈ multipleSet S H M J (Effective.support data)) :
      ∃ E : Finset ι, E.card ≤ 1 ∧ ∀ i ∉ E, near (sampledAngle θ ω i) n ρ := by
    obtain ⟨E,cap,h⟩ := test n hn
    refine ⟨E,cap,fun i hi => ?_⟩
    let l := (ω i).1.val+1
    have le : (l:ℝ) ≤ (M:ℝ)^44 := by exact_mod_cast (Nat.succ_le_of_lt (ω i).1.isLt)
    obtain ⟨k,g⟩ := near_mul_angle (h i hi) l
    refine ⟨k,g.trans ((mul_le_mul_of_nonneg_right le (by positivity)).trans_eq ?_)⟩
    unfold ρ
    rw [show (52:ℕ)=44+8 by decide,pow_add]
    field_simp [pn]
  have margin (j : ℤ) : μ (sampleMarginFail θ (M^2) (d*ρ) j) ≤ ENNReal.ofReal (1/(100*(M:ℝ)^2)) := by
    refine (sampleMargin_bound pU θ (M^2) (by positivity) small j).trans ?_
    have h := sampleMargin_numeric pm pK cardinal room
    have h₁ : 0 ≤ (Fintype.card ι:ℝ) := Nat.cast_nonneg _
    have h₂ : 0 ≤ ((2*M^2+1:ℕ):ℝ) := Nat.cast_nonneg _
    rw [← ENNReal.ofReal_natCast (Fintype.card ι),← ENNReal.ofReal_natCast (2*M^2+1),
      ← ENNReal.ofReal_mul h₁,← ENNReal.ofReal_mul (mul_nonneg h₁ h₂)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,ρ] using h
  have stable (j : ℤ) (ω : ι → PhaseSample U)
      (good : ω ∉ sampleMarginFail θ (M^2) (d*ρ) j) (h : ℤ) (hh : |h| ≤ (M^2:ℕ))
      (i : ι) (n : ℕ) (close : near (sampledAngle θ ω i) n (d*ρ)) :
      sampledSign θ ω i (j+h+n) = sampledSign θ ω i (j+h) := by
    have m : signMargin (sampledPhase θ ω i (j+h)) (d*ρ) := by
      by_contra fail
      exact good (mem_iUnion.mpr ⟨i,mem_iUnion₂.mpr
        ⟨h,Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hh)),fail⟩⟩)
    have e := signNear m close
    unfold sampledSign sampledPhase at *
    push_cast
    rw [add_mul,← add_assoc]
    simpa only [Int.cast_add] using e
  have m (j z₀ : ℤ) : MeasurableSet {ω : ι → PhaseSample U | z₀ ≤ ∑ i, sampledSign θ ω i j} :=
    measurableSet_le measurable_const (measurable_sampledScore θ j)
  exact scoreFromSampling μ hs sol data hm pm gh hi (sampledAngle θ) (sampledSign θ)
    (fun ω i j => signUnit _) (by positivity) sampledTest z (sampleMarginFail θ (M^2) (d*ρ))
    stable (fun j => m j (z+2*d)) (fun j => m j (z-2*d)) (measurableSet_sampleMarginFail θ _ _)
    (fun j _ => top j) (fun j _ => margin j) (fun j _ h hh => pair j h hh)
    (by simpa only [Nat.cast_pow] using scoreBudget (G:=M^2) (Nat.pow_pos pm))
