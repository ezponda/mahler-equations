import ArticleOne.I4ContactoEffective
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {S : Alphabet} {f : Series}

theorem growthRow (hs : PrimeSet S) (a : Data S f) (j : a.L) :
    ∃ (s : Constants) (k : ℕ), ∀ t b, index S b < 2^t →
      Weight s (k*t) (MvPowerSeries.coeff b (a.U j)) := by
  let R := applyOp S (a.N j) PowerSeries.X
  have good : AllowedRHS R := by
    apply allowedOp hs
    rw [← impulseSeed]
    exact seedSpaceAllowed (seedMem none)
  obtain ⟨g,hg,e⟩ := (profileCriterion hs a.Q R good.1).mpr (by
    intro y
    refine ⟨a.U j * profile S y PowerSeries.X,?_⟩
    rw [← mul_assoc,a.row]
    exact rowAction hs y.property _ _)
  obtain ⟨s,k,h⟩ := growthRegular hs hg a.Q a.unit (by rw [e];exact good)
  have hy : PrimitiveIndex S 1 := ⟨by decide,fun p => (hs _ p.property).not_dvd_one⟩
  have delta : profile S 1 PowerSeries.X = 1 := by
    apply MvPowerSeries.ext
    intro b
    have eq : index S b = 1 ↔ b = 0 := ⟨fun u => indexInj hs (u.trans (by simp [index])),
      by rintro rfl; simp [index]⟩
    rw [profileCoeff,PowerSeries.coeff_X,MvPowerSeries.coeff_one]
    simp [eq]
  have u : a.U j = profile S 1 g := by
    apply (regular a).mul_right_inj.mp
    rw [a.row,← rowAction hs hy,e,show R = _ from rfl,rowAction hs hy,delta,mul_one]
  refine ⟨s,k,fun t b hb => ?_⟩
  rw [u,profileCoeff,mul_one]
  exact h t _ hb

theorem seedAllowed (i : Option Label) : AllowedRHS (basisSeed i) :=
  seedSpaceAllowed (seedMem i)

def piece (hs : PrimeSet S) (a : Data S f) (j : a.L) (H W : ℕ) :=
  applyOp S (inversePrefix hs H W (a.U j)) (basisSeed j.val)

theorem growthPiece (hs : PrimeSet S) (a : Data S f) (j : a.L) :
    ∃ (s : Constants) (k : ℕ), ∀ H W, 0 < W → ∀ t n : ℕ, n < 2^t →
      Weight s (k*t) (PowerSeries.coeff n (piece hs a j H W)) := by
  obtain ⟨s,k,b⟩ := growthRHS (seedAllowed j.val)
  obtain ⟨u,l,c⟩ := growthRow hs a j
  refine ⟨u ∪ s,l+k+1,?_⟩
  intro H W hw t n hn
  let R := basisSeed j.val
  let P := inversePrefix hs H W (a.U j)
  let T := P.support.filter (fun i => index S i ≤ n)
  have size : T.card ≤ 2^t := by
    apply le_trans _ (le_of_eq (card_range (2^t)))
    exact card_le_card_of_injOn (index S)
      (fun i hi => mem_range.mpr (lt_of_le_of_lt (mem_filter.mp hi).2 hn))
      (indexInj hs).injOn
  have eq : PowerSeries.coeff n (piece hs a j H W) =
      ∑ i ∈ T, P.coeff i * PowerSeries.coeff n (V (index S i) R) := by
    simp only [piece,applyOp,map_sum,PowerSeries.coeff_smul,smul_eq_mul]
    symm
    apply Finset.sum_subset (show T ⊆ P.support from filter_subset _ _)
    intro i hi ne
    have nd : n < index S i := lt_of_not_ge (fun e => ne (mem_filter.mpr ⟨hi,e⟩))
    have z := (seedAllowed j.val).1
    rw [V,PowerSeries.coeff_mk,Nat.div_eq_of_lt nd,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,z,ite_self,mul_zero]
  rw [eq,Nat.add_mul,one_mul,Nat.add_mul]
  apply Weight.sum _ _ size
  intro i hi
  have lt := lt_of_le_of_lt (mem_filter.mp hi).2 hn
  apply Weight.mul
  · rw [show P = _ from rfl,prefixCoefficient hs H hw]
    split
    · exact weightExtend subset_union_left (c t i lt)
    · exact .zero _
  · rw [V,PowerSeries.coeff_mk]
    split
    · exact weightExtend subset_union_right (b t _ (lt_of_le_of_lt (Nat.div_le_self _ _) hn))
    · exact .zero _
