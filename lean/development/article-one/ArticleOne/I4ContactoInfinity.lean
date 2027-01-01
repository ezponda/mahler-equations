import ArticleOne.I4ContactoPull
import Mathlib.FieldTheory.RatFunc.Degree
open Polynomial
noncomputable section
namespace I4Contacto
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
lemma addDegree {f g : RatFunc K} {D : ℕ} (a : f.intDegree ≤ D) (b : g.intDegree ≤ D) :
    (f+g).intDegree ≤ D := by
  by_cases z : f+g = 0
  · simp [z]
  by_cases e : g = 0
  · simpa [e]
  exact (RatFunc.intDegree_add_le e z).trans (max_le a b)

lemma denseDegree (A : ι → K[X]) (F : ι → RatFunc K) (D : ℕ)
    (degree : ∀ i, (A i).natDegree ≤ D) (bounded : ∀ i, (F i).intDegree ≤ 0) :
    (∑ i, emb (A i)*F i).intDegree ≤ D := by
  classical
  generalize (Finset.univ : Finset ι) = T
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi]
    apply addDegree _ ih
    by_cases z : emb (A i) = 0
    · simp [z]
    by_cases y : F i = 0
    · simp [y]
    rw [RatFunc.intDegree_mul z y,emb,RatFunc.intDegree_polynomial]
    have := bounded i
    have := degree i
    omega

lemma spacedCoeff (A E : K[X]) {D s r : ℕ} (degree : A.natDegree ≤ D)
    (big : 2*D < s) (wide : D < r) (divs : r ∣ s)
    (gap : ∀ j, E.coeff j ≠ 0 → s ≤ 2*j → r ∣ j) (k : ℕ) (hk : k ≤ D) :
    (A*E).coeff (k+s) = A.coeff k * E.coeff s := by
  classical
  rw [coeff_mul,Finset.sum_eq_single (k,s)]
  · rintro ⟨i,j⟩ hij ne
    simp only [Finset.mem_antidiagonal] at hij
    change A.coeff i * E.coeff j = 0
    by_cases ai : A.coeff i = 0
    · simp [ai]
    by_cases ej : E.coeff j = 0
    · simp [ej]
    have di : i ≤ D := by
      by_contra! h
      exact ai (coeff_eq_zero_of_natDegree_lt (degree.trans_lt h))
    have dj := gap j ej (by omega)
    have js : j = s := by
      rcases lt_trichotomy j s with l|e|g
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) (Nat.dvd_sub divs dj)
        omega
      · exact e
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt g) (Nat.dvd_sub dj divs)
        omega
    exact (ne (Prod.ext (by simp; omega) js)).elim
  · simp

theorem infinityRows (A E : ι → K[X]) (F : ι → RatFunc K) (P : K[X])
    {D s r : ℕ} (degree : ∀ i, (A i).natDegree ≤ D) (dp : P.natDegree ≤ D)
    (bounded : ∀ i, (F i).intDegree ≤ 0)
    (relation : ∑ i, emb (A i)*(emb (E i)+F i) = emb P)
    (big : 2*D < s) (wide : D < r) (divs : r ∣ s)
    (gap : ∀ i j, (E i).coeff j ≠ 0 → s ≤ 2*j → r ∣ j) (k : ℕ) :
    ∑ i, (A i).coeff k * (E i).coeff s = 0 := by
  by_cases hk : k ≤ D
  · have eq : emb (∑ i, A i * E i) = emb P + -(∑ i, emb (A i)*F i) := by
      simp only [map_sum,map_mul,← sub_eq_add_neg]
      rw [eq_sub_iff_add_eq]
      simpa only [mul_add,Finset.sum_add_distrib] using relation
    have d : (emb (∑ i, A i * E i)).intDegree ≤ D := by
      rw [eq]
      apply addDegree
      · rw [emb,RatFunc.intDegree_polynomial]
        exact_mod_cast dp
      · rw [RatFunc.intDegree_neg]
        exact denseDegree A F D degree bounded
    rw [emb,RatFunc.intDegree_polynomial] at d
    have z := coeff_eq_zero_of_natDegree_lt (p := ∑ i, A i * E i) (n := k+s) (by omega)
    rw [finsetSum_coeff] at z
    refine Eq.trans (Finset.sum_congr rfl ?_) z
    intro i _
    exact (spacedCoeff _ _ (degree i) big wide divs (gap i) k hk).symm
  · apply Finset.sum_eq_zero
    intro i _
    rw [coeff_eq_zero_of_natDegree_lt ((degree i).trans_lt (not_le.mp hk)),zero_mul]
