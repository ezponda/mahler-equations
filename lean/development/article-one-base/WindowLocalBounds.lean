import WindowLocalValues
import WindowFilterTaylorBounds
import AtomBandCosts

/-! Polynomial cost of the signed regular and impulse rows. The
filter mass, the number of near choices, and the seed growth
exponents are fixed before the window radius. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I X : Type} [Fintype I] [Fintype X] {G : ℕ}

theorem localWindowPolynomialCost (hs : PrimeSet S) (Q : MvPolynomial S ℚ)
    (qu : MvPolynomial.constantCoeff (rationalOp Q) = 1)
    (label : X → IntegralSeedLabel) (R : X → RowRing S) (b : X → S →₀ ℕ)
    (regularity : ∀ i, (rationalOp Q : RowRing S)*R i =
      (Manuscript.rayMonomial S (b i) : MvPolynomial S K))
    (stride B mass : ℕ) (massPositive : 1 ≤ mass) :
    ∃ r : ℕ, ∀ w : ℕ, 2 ≤ w → ∀
      (a : I → S →₀ ℕ) (L δ mesh : ℝ) (P : WindowBoxTag S G I → Polynomial ℤ) (reg : Finset I)
      (j : I) (i : X) (u : ℕ),
      index S (a j) ≤ w^stride → u ≤ w^stride →
      (∀ q ∈ windowBoxPositions S G a δ mesh, 0 < (P q).coeff 0 ∧ filterMass (P q) ≤ mass) →
      ‖embed (localWindowValue P a L δ B reg j (label i) (R i) u)‖ ≤ (w:ℝ)^r := by
  let Qb := ∏ p : S, p.val
  obtain ⟨b₀,hb₀⟩ := pow_unbounded_of_one_lt (Qb:ℝ) (by norm_num : (1:ℝ) < 2)
  obtain ⟨opCost,opBound⟩ := atomBandRowCosts hs Q qu stride
  choose seedCost seedBound using fun i : X =>
    windowArchimedeanCost (growthRHS (label i).allowed) (stride+b₀)
  let e := ∑ i : X, seedCost i
  let C := ((B+1:ℕ):ℝ)^S.card*(mass:ℝ)^S.card
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨opCost+e+c,?_⟩
  intro w hw a L δ mesh P reg j i u cut uCut control
  have one : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have sizeW : (2:ℝ) ≤ w := by exact_mod_cast hw
  obtain ⟨den,dp,dc,entry⟩ := opBound w hw
  have scalar (e : S →₀ ℕ) (cap : index S e ≤ w^stride) :
      ‖embed (MvPowerSeries.coeff e (R i))‖ ≤ (w:ℝ)^opCost :=
    (entry _ _ _ (regularity i) cap).1
  unfold localWindowValue
  by_cases regular : j ∈ reg
  · rw [if_pos regular]
    by_cases impulse : label i = .impulse
    · simp [impulse]
    · rw [if_neg impulse,map_sum]
      apply (norm_sum_le _ _).trans
      let F := GoodNearChoices a j P (label i).conductor B
      have term (d : F) :
          ‖embed (MvPowerSeries.coeff (a j-d.val.mask) (R i) *
            PowerSeries.coeff (d.val.multiplier*u-d.val.correction (a j) L δ) (label i).series *
              d.val.weights P j)‖ ≤ (w:ℝ)^(opCost+e)*(mass:ℝ)^S.card := by
        have op := scalar (a j-d.val.mask) ((d.val.operator_index hs (a j) (fun p hp => (d.property p hp).1)) ▸
          (Nat.div_le_self _ _).trans cut)
        have db : d.val.multiplier ≤ Qb :=
          prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun _ _ => Nat.zero_le _)
            (fun p _ _ => (hs p p.property).pos)
        have Qcap : Qb ≤ w^b₀ := by exact_mod_cast hb₀.le.trans (pow_le_pow_left₀ (by norm_num) sizeW b₀)
        have tBound : d.val.multiplier*u-d.val.correction (a j) L δ ≤ w^(stride+b₀) := by
          rw [pow_add]
          exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul (db.trans Qcap) uCut).trans_eq (mul_comm _ _))
        have seed := (seedBound i w hw _ tBound).trans (pow_le_pow_right₀ one
          (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)))
        have weights : ‖embed (d.val.weights P j)‖ ≤ (mass:ℝ)^S.card := by
          rw [NearChoices.weights,map_prod,norm_prod]
          have factor (p : S) (hp : p ∈ d.val.active) :
              ‖embed (((P (windowNearEmbedding S G j p)).coeff (d.val p).val:K) /
                ((P (windowNearEmbedding S G j p)).coeff 0:K))‖ ≤ mass := by
            have located : windowNearEmbedding S G j p ∈ windowBoxPositions S G a δ mesh := by
              change Sum.inr (j,p) ∈ windowBoxPositions S G a δ mesh
              rw [windowBoxPositions]
              exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,(d.property p hp).1⟩)
            have nonzero : (1:ℝ) ≤ ‖embed ((P (windowNearEmbedding S G j p)).coeff 0:K)‖ := by
              rw [map_intCast,Complex.norm_intCast]
              exact_mod_cast Int.one_le_abs (control _ located).1.ne'
            rw [map_div₀,norm_div]
            apply (div_le_self (norm_nonneg _) nonzero).trans
            rw [map_intCast,Complex.norm_intCast]
            exact_mod_cast (show |(P (windowNearEmbedding S G j p)).coeff (d.val p).val| ≤ (mass:ℤ) by
              rw [← Int.natCast_natAbs]
              exact_mod_cast (intCoeffLeMass _ _).trans (control _ located).2)
          have m1 : (1:ℝ) ≤ mass := by exact_mod_cast massPositive
          exact (prod_le_prod₀ (fun p _ => norm_nonneg _) factor).trans (by
            rw [prod_const]
            exact pow_le_pow_right₀ m1 (by simpa using card_le_univ d.val.active))
        simp only [map_mul,norm_mul]
        rw [pow_add]
        exact mul_le_mul (mul_le_mul op seed (norm_nonneg _) (by positivity)) weights (norm_nonneg _) (by positivity)
      refine (sum_le_sum (fun d _ => term d)).trans ?_
      have card : Fintype.card F ≤ (B+1)^S.card :=
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (by simp [NearChoices])
      rw [sum_const,nsmul_eq_mul]
      have card' : (Fintype.card F:ℝ) ≤ (((B+1:ℕ):ℝ))^S.card := by exact_mod_cast card
      have Ccap := hc.le.trans (pow_le_pow_left₀ (by norm_num) sizeW c)
      exact ((mul_le_mul_of_nonneg_right card' (by positivity)).trans_eq (by dsimp [C]; ring)).trans
        ((mul_le_mul_of_nonneg_left Ccap (by positivity)).trans_eq (pow_add _ _ _).symm)
  · rw [if_neg regular]
    by_cases h : label i = .impulse
    · rw [if_pos h]
      exact (scalar (a j) cut).trans (pow_le_pow_right₀ one (by omega))
    · rw [if_neg h,map_zero,norm_zero]
      positivity

end ArticleI.Manuscript.WindowRawArrays
