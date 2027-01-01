import ArticleOne.I4ContactoAngleScoreVector
import ArticleOne.I4ContactoAngleScoreQuantile
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def positiveBits {ι : Type} [Fintype ι] (b : ι → Bool) : Finset ι :=
  univ.filter (fun i => b i = true)

theorem scoreFromBits {ι : Type} [Fintype ι] (b : ι → Bool) :
    (∑ i, bitSign (b i)) = 2*((positiveBits b).card:ℤ)-Fintype.card ι := by
  have e (i : ι) : bitSign (b i) = 2*(if b i = true then (1:ℤ) else 0)-1 := by cases b i <;> decide
  simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [← sum_filter]
  simp [positiveBits]

theorem positiveBits_injective {ι : Type} [Fintype ι] :
    Function.Injective (positiveBits (ι:=ι)) := by
  intro u v eq
  funext i
  have hh : i ∈ positiveBits u ↔ i ∈ positiveBits v := by rw [eq]
  simp only [positiveBits,mem_filter_univ] at hh
  cases hu : u i <;> cases hv : v i <;> simp_all

theorem bitLayerCard {ι : Type} [Fintype ι] (k : ℕ) :
    (univ.filter (fun b : ι → Bool => (positiveBits b).card = k)).card =
      (Fintype.card ι).choose k := by
  rw [← card_univ,← card_powersetCard k (univ : Finset ι)]
  refine card_nbij positiveBits ?_ positiveBits_injective.injOn ?_
  · intro b hb
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hb).2⟩
  · intro V hV
    let b (i : ι) := decide (i ∈ V)
    have eq : positiveBits b = V := by ext i; simp [positiveBits,b]
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,(congrArg Finset.card eq).trans ((mem_powersetCard.mp hV).2)⟩,eq⟩

theorem bitTailCard {ι : Type} [Fintype ι] (k : ℕ) :
    (univ.filter (fun b : ι → Bool => k ≤ (positiveBits b).card)).card =
      ∑ j ∈ Finset.Icc k (Fintype.card ι), (Fintype.card ι).choose j := by
  let V := Finset.Icc k (Fintype.card ι)
  have e : (univ.filter (fun b : ι → Bool => k ≤ (positiveBits b).card)) =
      univ.filter (fun b : ι → Bool => (positiveBits b).card ∈ V) := by
    ext b
    simp [V,card_le_univ]
  rw [e,← sum_card_fiberwise_eq_card_filter (univ : Finset (ι → Bool)) V (fun b => (positiveBits b).card)]
  exact sum_congr rfl fun j _ => bitLayerCard (ι:=ι) j

theorem sampledScore_binomial {ι : Type} [Fintype ι] {U : ℕ} (pU : 0 < U)
    (θ : ι → ℝ) (j : ℤ) (k : ℕ) :
    phaseLaw ι U {ω | 2*(k:ℤ)-Fintype.card ι ≤ ∑ i, sampledSign θ ω i j} =
      ENNReal.ofReal (binomialTail (Fintype.card ι) k) := by
  let a (i : ι) (u : Fin U) := (j:ℝ)*(((u.val+1:ℕ):ℝ)*θ i)
  let V := univ.filter (fun b : ι → Bool => k ≤ (positiveBits b).card)
  have eq : {ω : ι → PhaseSample U | 2*(k:ℤ)-Fintype.card ι ≤ ∑ i, sampledSign θ ω i j} =
      {ω | (fun i => sampleCoordinate (a i) (ω i)) ∈ V} := by
    ext ω
    let bit (i : ι) := sampleCoordinate (a i) (ω i)
    have same (i : ι) : sampledSign θ ω i j = bitSign (bit i) := (bitSign_scoreBit _).symm
    change (2*(k:ℤ)-Fintype.card ι ≤ ∑ i, sampledSign θ ω i j) ↔ bit ∈ V
    rw [show bit ∈ V ↔ k ≤ (positiveBits bit).card from mem_filter_univ bit]
    simp only [same,scoreFromBits]
    omega
  rw [eq,phaseLaw_bitEvent pU,bitTailCard]
  unfold binomialTail binomialMass
  rw [← sum_div,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
  norm_num [one_div,ENNReal.inv_pow,div_eq_mul_inv]
