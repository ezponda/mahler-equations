import ArticleOne.I4ContactoRow
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {S : Alphabet} {f : Series} {ι : Type}

lemma cutZero (hs : PrimeSet S) (a : Data S f) (H W : ℕ) :
    PowerSeries.constantCoeff (cut hs a H W) = 0 := by
  rw [cut,expression,map_sum]
  exact sum_eq_zero fun i _ => opNormalized _ (basisZero _)

theorem growthPrefixes (hs : PrimeSet S) (a : Data S f) :
    ∃ (s : Constants) (k : ℕ), ∀ H W, 0 < W → ∀ t n : ℕ, n < 2^t →
      Weight s (k*t) (PowerSeries.coeff n (cut hs a H W)) := by
  choose u l h using growthPiece hs a
  refine ⟨univ.biUnion u,univ.sup l+Fintype.card a.L,?_⟩
  intro H W hw t n hn
  by_cases ht : t = 0
  · rw [ht,pow_zero] at hn
    rw [show n = 0 by omega,PowerSeries.coeff_zero_eq_constantCoeff_apply,cutZero]
    exact .zero _
  rw [cut,expression,map_sum,Nat.add_mul]
  have size : (univ : Finset a.L).card ≤ 2^(Fintype.card a.L*t) := by
    rw [card_univ]
    exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ht)) Nat.lt_two_pow_self.le
  apply Weight.sum _ _ size
  intro i hi
  exact .raise (weightExtend (subset_biUnion_of_mem u hi) (h i H W hw t n hn))
    (Nat.mul_le_mul_right _ (le_sup hi))
theorem growthTails (hf : SolutionOn S f) (a : Data S f) :
    ∃ (s : Constants) (k : ℕ), ∀ H W, 0 < W → ∀ t n : ℕ, n < 2^t →
      Weight s (k*t) (PowerSeries.coeff n (f - cut hf.1 a H W)) := by
  obtain ⟨s,k,h⟩ := growthSolution hf
  obtain ⟨u,l,b⟩ := growthPrefixes hf.1 a
  refine ⟨s ∪ u,k+l+1,?_⟩
  intro H W hw t n hn
  rw [map_sub]
  by_cases ht : t = 0
  · rw [ht,pow_zero] at hn
    rw [show n = 0 by omega,PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,cutZero,sub_zero,hf.2.1]
    exact .zero _
  rw [Nat.add_mul,one_mul,Nat.add_mul,sub_eq_add_neg]
  exact .raise (weightAdd (Weight.raise (weightExtend subset_union_left (h t n hn))
    (Nat.le_add_right _ (l*t))) (Weight.raise (Weight.neg (weightExtend subset_union_right
    (b H W hw t n hn))) (Nat.le_add_left _ _))) (by omega)

theorem familyGrowth [Fintype ι] {S : Alphabet} {f : ι → Series} (hs : PrimeSet S)
    (hf : ∀ i, SolutionOn S (f i)) (a : ∀ i, Data S (f i)) :
    ∃ (s : Constants) (k : ℕ), ∀ H W, 0 < W → ∀ i t n, n < 2^t →
      Weight s (k*t) (PowerSeries.coeff n (f i - cut hs (a i) H W)) := by
  classical
  choose u l h using fun i => growthTails (hf i) (a i)
  refine ⟨univ.biUnion u,univ.sup l,?_⟩
  intro H W hw i t n hn
  have sub : u i ⊆ univ.biUnion u := subset_biUnion_of_mem u (mem_univ i)
  exact .raise (weightExtend sub (h i H W hw t n hn))
    (Nat.mul_le_mul_right _ (le_sup (mem_univ i)))
