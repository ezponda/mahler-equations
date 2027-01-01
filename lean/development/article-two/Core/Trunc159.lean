import Core.Return159
namespace II159
open WittVector
variable {l : ℕ} [Fact l.Prime] {R : Type} [CommRing R] [CharP R l]

theorem cut (N d : ℕ) (u v : WittVector l R)
    (h : ∀ i, i + (if d=1 ∨ d=l then 0 else 1) < N → u.coeff i = v.coeff i)
    (z : WittVector l R) :
    truncate N ((scale l d : WittVector l R) * z *
      (if d = l then WittVector.frobenius u else u)) =
    truncate N ((scale l d : WittVector l R) * z *
      (if d = l then WittVector.frobenius v else v)) := by
  by_cases hd : d = 1 ∨ d = l
  · simp only [hd,↓reduceIte,Nat.add_zero] at h
    rw [map_mul,map_mul (truncate N) ((scale l d : WittVector l R) * z)]
    congr 1
    apply TruncatedWittVector.ext
    intro i
    rw [coeff_truncate,coeff_truncate]
    split
    · rw [coeff_frobenius_charP,coeff_frobenius_charP,h i i.isLt]
    · exact h i i.isLt
  have hn : d ≠ l := fun e => hd (Or.inr e)
  simp only [scale,hn,show d ≠ 1 from fun e => hd (Or.inl e),or_false,↓reduceIte] at *
  have eh : truncate N (u * (l : WittVector l R)^1) =
      truncate N (v * (l : WittVector l R)^1) := by
    apply TruncatedWittVector.ext
    intro i
    rw [coeff_truncate,coeff_truncate]
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => rw [mul_pow_charP_coeff_zero _ (by exact Nat.zero_lt_one),
        mul_pow_charP_coeff_zero _ (by exact Nat.zero_lt_one)]
    | succ i =>
      change (u * (l : WittVector l R)^1).coeff (i+1) = (v * (l : WittVector l R)^1).coeff (i+1)
      rw [mul_pow_charP_coeff_succ,mul_pow_charP_coeff_succ,h i hi]
  rw [pow_one] at eh
  rw [mul_comm _ z,mul_assoc,mul_comm (l : WittVector l R) u,
      mul_assoc z (l : WittVector l R) v,mul_comm (l : WittVector l R) v,
      map_mul,eh,map_mul (truncate N) z]
end II159
