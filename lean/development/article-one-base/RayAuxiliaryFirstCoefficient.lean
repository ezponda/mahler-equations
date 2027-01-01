import RayAuxiliaryExistence

/-! Removing the first power whose coefficient is nonzero preserves
the auxiliary identity and identifies its value at a zero of F. -/

namespace ArticleI.Manuscript

open scoped BigOperators

set_option autoImplicit false

theorem rayAuxiliary_firstCoefficient {R : Type} [Zero R] {d : ℕ}
    (P : Fin (d+1) → R) (nonzero : P ≠ 0) :
    ∃ j : Fin (d+1), P j ≠ 0 ∧ ∀ i : Fin (d+1), i < j → P i = 0 := by
  classical
  let S := Finset.univ.filter fun i => P i ≠ 0
  have some : S.Nonempty := by
    by_contra h
    apply nonzero
    funext j
    by_contra hz
    exact h ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨j, hj, least⟩ := Finset.exists_min_image S Fin.val some
  refine ⟨j, (Finset.mem_filter.1 hj).2, fun i small => ?_⟩
  by_contra nonzero_i
  exact (not_le_of_gt small) (least i (Finset.mem_filter.2 ⟨Finset.mem_univ _, nonzero_i⟩))

theorem rayAuxiliary_removeFirstPower {R : Type} [CommSemiring R] {d : ℕ}
    (P : Fin (d+1) → R) (F : R) (j : Fin (d+1))
    (least : ∀ i : Fin (d+1), i < j → P i = 0) :
    F ^ j.val * (∑ i, P i * F ^ (i.val-j.val)) = ∑ i, P i * F ^ i.val := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i < j
  · rw [least i hi, zero_mul, mul_zero, zero_mul]
  · have hb : j.val ≤ i.val := not_lt.1 hi
    calc
      _ = P i * (F^j.val * F^(i.val-j.val)) := by ac_rfl
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hb]

theorem rayAuxiliary_removeFirstPower_eval {R S : Type} [CommSemiring R] [CommSemiring S] {d : ℕ}
    (P : Fin (d+1) → R) (F : R) (j : Fin (d+1)) (ev : R →+* S)
    (least : ∀ i : Fin (d+1), i < j → P i = 0) (zero : ev F = 0) :
    ev (∑ i, P i * F ^ (i.val-j.val)) = ev (P j) := by
  classical
  simp only [map_sum, map_mul, map_pow, zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    rcases lt_or_gt_of_ne ne with hi | hi
    · simp [least i hi]
    · have hpos : i.val - j.val ≠ 0 := Nat.sub_ne_zero_of_lt hi
      simp [zero_pow hpos]
  · simp

end ArticleI.Manuscript
