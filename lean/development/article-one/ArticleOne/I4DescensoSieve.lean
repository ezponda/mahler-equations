import ArticleOne.I4DescensoShifts
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real
open scoped Classical
noncomputable section

theorem cells (S : Alphabet) (hs : PrimeSet S) (Q f k F : ℕ) (qp : 0 < Q) (fp : 0 < f)
    (pairs : Finset (ℕ × ℕ)) (pos : ∀ a ∈ pairs, 0 < a.2) (U V : ℝ)
    (size : let R := f * extraPrimeProduct S f * (2*pairs.card+3)+1
            (↑(F*R):ℝ) ≤ V ∧ (↑((k+1)*R):ℝ) ≤ U) (up : 0 < U)
    (a : ℕ) (unit : a.Coprime f) :
    ∃ u : Fin k → ℕ, StrictMono u ∧ ∀ j, U ≤ (u j:ℝ) ∧ (u j:ℝ) ≤ 2*U ∧
      u j ≡ a [MOD f] ∧ (∀ p ∈ S, ¬p ∣ u j) ∧
      ∀ z ∈ pairs, u j * Q ≠ z.1 + z.2 ∧
        (u j * Q ≡ z.1 [MOD z.2] → (↑(F*(z.2/z.2.gcd Q)):ℝ) ≤ V) := by
  obtain ⟨r,lift⟩ := conductorProgression S f a hs unit
  let M := f * extraPrimeProduct S f
  have mp : 0 < M := Nat.mul_pos fp (prod_pos fun p hp => (hs _ (mem_filter.mp hp).1).pos)
  let W := M*(2*pairs.card+3)
  let R := W+1
  let lo := fun j : Fin k => ⌈U⌉₊ + j.val*R
  obtain ⟨u,h⟩ := selectWindowProgressions Q 1 R M qp (Nat.succ_pos W) mp pairs lo
    (fun j => lo j+W) (fun _ => r) pos (by
      intro j
      rw [Nat.add_sub_cancel_left,Nat.div_eq_of_lt (show W < R by unfold R; omega)]
      unfold W
      simp only [zero_add,one_add_one_eq_two,mul_comm pairs.card 2,le_refl])
  refine ⟨u,?_,?_⟩
  · intro i j ij
    have hi := (mem_Icc.mp (h i).1).2
    have hj := (mem_Icc.mp (h j).1).1
    have d := Nat.mul_le_mul_right R (show i.val+1 ≤ j.val from ij)
    rw [Nat.succ_mul] at d
    unfold lo at hi hj
    omega
  intro j
  obtain ⟨interval,cong,test⟩ := h j
  obtain ⟨hl,hh⟩ := mem_Icc.mp interval
  obtain ⟨res,prime⟩ := lift _ cong
  refine ⟨(Nat.le_ceil U).trans (by exact_mod_cast (show ⌈U⌉₊ ≤ u j from
    (Nat.le_add_right _ _).trans hl)),?_,res,prime,?_⟩
  · have d := Nat.mul_le_mul_right R (show j.val+1 ≤ k from j.isLt)
    rw [Nat.succ_mul] at d
    unfold lo at hh
    have b : u j ≤ ⌈U⌉₊ + k*R := by omega
    have c : (u j:ℝ) ≤ ↑⌈U⌉₊ + ↑(k*R) := by exact_mod_cast b
    have v : (↑((k+1)*R):ℝ) ≤ U := size.2
    rw [Nat.succ_mul,Nat.cast_add] at v
    have rp : (1:ℝ) ≤ R := by exact_mod_cast Nat.succ_pos W
    linarith [Nat.ceil_lt_add_one up.le]
  intro z hz
  obtain ⟨t,g⟩ := test z hz
  refine ⟨by simpa using t 1 (by simp),fun eq => ?_⟩
  have lt : z.2/z.2.gcd Q < R := lt_of_not_ge (fun ge => g ge eq)
  exact le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left F lt.le)) size.1
end
end I4Descenso
