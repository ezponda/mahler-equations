import Exact.Weight

/-! Dyadic coefficient bounds from the regular operator recurrence. -/
noncomputable section
namespace ArticleI
open scoped Classical
variable {S : Alphabet} {f : Series}

theorem growthRegular (hs : PrimeSet S) (hz : PowerSeries.constantCoeff f = 0)
    (Q : MvPolynomial S K) (unit : MvPolynomial.constantCoeff Q ≠ 0)
    (r : AllowedRHS (applyOp S Q f)) : LogGrowth f := by
  obtain ⟨s,k,h⟩ := growthRHS r
  let c := Q.coeff 0
  have nc : c ≠ 0 := by rwa [MvPolynomial.constantCoeff_eq] at unit
  let T := Q.support.erase 0
  let u := insert c⁻¹ (s ∪ T.image Q.coeff)
  let W := k+T.card+3
  have recEq (n) : PowerSeries.coeff n f = c⁻¹ * (PowerSeries.coeff n (applyOp S Q f) -
      ∑ a ∈ T, Q.coeff a * PowerSeries.coeff n (V (index S a) f)) := by
    rw [applyOp,← Finset.sum_erase_add _ _ (MvPolynomial.mem_support_iff.mpr nc),map_add,
      map_sum,show index S 0 = 1 by simp [index],Vone]
    simp only [PowerSeries.coeff_smul,smul_eq_mul,T,add_sub_cancel_left]
    exact (inv_mul_cancel_left₀ nc _).symm
  refine ⟨u,W,?_⟩
  intro t
  induction t with
  | zero =>
    intro n hn
    rw [pow_zero] at hn
    rw [show n = 0 by omega,PowerSeries.coeff_zero_eq_constantCoeff_apply,hz]
    exact .zero _
  | succ t ih =>
    intro n hn
    rw [pow_succ] at hn
    have low (a) (ha : a ∈ T) :
        Weight u (1+W*t) (Q.coeff a * PowerSeries.coeff n (V (index S a) f)) := by
      have gt : 1 < index S a := by
        have ne : index S a ≠ 1 := fun e => (Finset.mem_erase.mp ha).1
          (indexInj hs (e.trans (by simp [index])))
        have pos := indexPos hs a
        omega
      refine .mul (.atom _ (Finset.mem_insert_of_mem (Finset.mem_union.mpr
        (.inr (Finset.mem_image_of_mem Q.coeff ha))))) ?_
      rw [V,PowerSeries.coeff_mk]
      split
      · exact ih _ ((Nat.div_lt_iff_lt_mul (by omega : 0 < index S a)).mpr
          (lt_of_lt_of_le hn (Nat.mul_le_mul_left _ gt)))
      · exact .zero _
    have prev := Weight.sum T _ (Nat.lt_two_pow_self (n:=T.card)).le low
    have src := weightExtend (show s ⊆ u from Finset.Subset.trans Finset.subset_union_left
      (Finset.subset_insert _ _)) (h (t+1) n (by rwa [pow_succ]))
    have wk : k ≤ W := by unfold W;omega
    have kt := Nat.mul_le_mul_right t wk
    rw [recEq,sub_eq_add_neg,Nat.mul_succ]
    exact Weight.raise (Weight.mul (Weight.atom _ (Finset.mem_insert_self _ _))
      (weightAdd (Weight.raise src (show k*(t+1) ≤ W*t+(k+T.card+1) by
        rw [Nat.mul_succ];omega)) (Weight.raise (Weight.neg prev) (by omega))))
      (by unfold W at *; omega)

theorem growthSolution (hf : SolutionOn S f) : LogGrowth f := by
  obtain ⟨a⟩ := preparePrefix hf
  exact growthRegular hf.1 hf.2.1 a.Q a.unit a.rhs

theorem growthInverse (hs : PrimeSet S) (a : PrefixData S f) :
    ∃ (s : Constants) (k : ℕ), ∀ t b, index S b < 2^t →
      Weight s (k*t) (MvPowerSeries.coeff b a.U) := by
  have z : PowerSeries.constantCoeff (PowerSeries.X : Series) = 0 := by simp
  have q : ∀ y : Indices S, (a.Q : RowRing S) ∣ profile S y PowerSeries.X := by
    intro y
    exact ⟨a.U * profile S y PowerSeries.X,
      by rw [← mul_assoc,mul_comm (a.Q : RowRing S),a.inv,one_mul]⟩
  obtain ⟨g,hg,e⟩ := (profileCriterion hs a.Q _ z).mpr q
  have good : AllowedRHS (applyOp S a.Q g) := by
    rw [e,← impulseSeed]
    exact seedSpaceAllowed (seedMem none)
  obtain ⟨s,k,h⟩ := growthRegular hs hg a.Q a.unit good
  have hy : PrimitiveIndex S 1 := ⟨by decide,fun p => (hs _ p.property).not_dvd_one⟩
  have delta : profile S 1 PowerSeries.X = 1 := by
    apply MvPowerSeries.ext
    intro b
    have eq : index S b = 1 ↔ b = 0 := ⟨fun u => indexInj hs (u.trans (by simp [index])),
      by rintro rfl; simp [index]⟩
    rw [profileCoeff,PowerSeries.coeff_X,MvPowerSeries.coeff_one]
    simp [eq]
  have v := rowAction hs hy a.Q g
  rw [e,delta] at v
  have u : a.U = profile S 1 g := by
    calc
      _ = a.U * 1 := (mul_one _).symm
      _ = _ := by rw [v,← mul_assoc,a.inv,one_mul]
  refine ⟨s,k,fun t b hb => ?_⟩
  rw [u,profileCoeff,mul_one]
  exact h t _ hb
end ArticleI
