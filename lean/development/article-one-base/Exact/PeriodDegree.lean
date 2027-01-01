import Exact.Denominators
import Exact.LargeLabel

/-! A period divisible by the conductor permits a uniform degree estimate
for every Euler weight, even after dilation. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
variable {M t k j s h : ℕ}

def lowerAt (χ : DirichletCharacter K M) (t j : ℕ) : Series :=
  ∑ i ∈ range j, ((t:K)^(j-i) * (j.choose i:K)) • weighted χ i

theorem differenceAt (χ : DirichletCharacter K M) (dvd : M ∣ t) (j : ℕ) :
    shortZ t (weighted χ j * (1-X^t) - lowerAt χ t j * X^t) := by
  apply finiteShort
  intro n hn
  have cast : (t : ZMod M) = 0 := by obtain ⟨l,rfl⟩ := dvd;simp
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1+t := ⟨n-t-1,by omega⟩
  simp only [map_sub,mul_sub,mul_one,coeff_mul_X_pow',lowerAt,map_sum,map_smul,
    smul_eq_mul,weighted,coeff_mk]
  have lt : t ≤ m+1+t := by omega
  simp only [if_pos lt,Nat.add_sub_cancel,if_neg (show m+1+t ≠ 0 by omega),
    if_neg (show m+1 ≠ 0 by omega),Nat.cast_add,cast,add_zero]
  rw [add_pow _ (t:K),sum_range_succ,add_mul,Finset.sum_mul]
  simp only [Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one,add_sub_cancel_right]
  apply sub_eq_zero.mpr
  apply sum_congr rfl
  intro i _
  ring

theorem weightBound (χ : DirichletCharacter K M) (dvd : M ∣ t) :
    ∀ k j : ℕ, j < k → shortZ (t*k) ((1-X^t)^k * weighted χ j) := by
  intro k
  induction k with
  | zero => intro j e;omega
  | succ k ih =>
    intro j lt
    have low : shortZ (t*k) ((1-X^t)^k * lowerAt χ t j) := by
      rw [lowerAt,mul_sum]
      apply shortSum
      intro i hi
      rw [mul_smul_comm]
      apply finiteShort
      intro n hn
      rw [map_smul,shortVanish (ih i (by have := mem_range.mp hi;omega)) hn,smul_zero]
    have w : shortZ (t*k) ((1-X^t)^k) := by
      cases k with
      | zero => exact ⟨1,by simp,by simp⟩
      | succ k => exact periodShort le_rfl
    have mono : shortZ t (X^t) := ⟨Polynomial.X^t,by simp,by simp⟩
    rw [Nat.mul_succ]
    have b := shortAdd (shortMul w (differenceAt χ dvd j)) (shortMul low mono)
    rwa [mul_sub,← mul_assoc,← mul_assoc,sub_add_cancel,mul_right_comm,← pow_succ] at b

theorem denseDegree (a : Label) (le : a.weight ≤ k) (hs : 0 < s) (dv : s*a.level ∣ t) :
    shortZ (t*(k+1)) (periodFactor t k * V s (basisSeed (some a))) := by
  have e : basisSeed (some a) = weighted a.χ a.weight := by
    ext n
    simp [basisSeed,seed,seedSequence,labelValue,weighted]
  obtain ⟨l,rfl⟩ := dv
  obtain ⟨P,b,eq⟩ := weightBound a.χ (dvd_mul_right a.level l) (k+1) _ (Nat.lt_succ_of_le le)
  refine ⟨Polynomial.expand K s P,?_,?_⟩
  · rw [Polynomial.natDegree_expand]
    exact (Nat.mul_le_mul_right _ b).trans (by apply le_of_eq;ring)
  rw [polyTranslate hs,eq,e,Vexpand hs.ne',Vexpand hs.ne',periodFactor]
  simp [pow_mul,mul_assoc]
end ArticleI
