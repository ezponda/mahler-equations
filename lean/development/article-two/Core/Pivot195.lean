import Core.Affine195
namespace II195
open II105 Finset
open scoped Classical
variable {K E I : Type} [Field K] [Field E] [Algebra K E] {l : ℕ}

theorem peel (hp : l.Prime) (n j : I → ℕ) (pos : ∀ i, 0 < n i)
    (inj : ∀ a b, n a = n b → j a = j b → a = b)
    (R : I → AffineRow K I)
    (support : ∀ a b, (R a).2 b ≠ 0 → j b ≤ j a ∧
      (n b = n a ∨ n b = n a*l ∨ ∃ d : ℕ, 1 < d ∧ ¬ l ∣ d ∧ n b = n a*d))
    (ok : ∀ a b k, n b = n a*l^k →
      (∃ z, n z = n a ∧ j z = j a ∧ (R a).2 z ≠ 0) ∨
      (∃ z, n z = n b*l ∧ j z = j b ∧ (R b).2 z ≠ 0)) :
    Peel R := by
  intro S hs
  obtain ⟨u,hu,top⟩ := exists_max_image S j hs
  let T := S.filter fun i => j i = j u
  let w (a : I) := ordCompl[l] (n a)
  obtain ⟨v,hv,bot⟩ := exists_min_image T w ⟨u,mem_filter.mpr ⟨hu,rfl⟩⟩
  let U := T.filter fun a => w a = w v
  have ne : U.Nonempty := ⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩
  let e (a) := (n a).factorization l
  obtain ⟨a,ha,low⟩ := exists_min_image U e ne
  obtain ⟨b,hb,high⟩ := exists_max_image U e ne
  have rep (i) (hi : i ∈ U) : n i = l^(e i)*w v := by
    rw [← (mem_filter.mp hi).2]
    exact (Nat.ordProj_mul_ordCompl_eq_self (n i) l).symm
  have cmp (i i') (hi : i ∈ U) (hi' : i' ∈ U) (le : e i ≤ e i') :
      n i' = n i*l^(e i'-e i) := by
    rw [rep i hi,rep i' hi',mul_right_comm,← pow_add,Nat.add_sub_of_le le]
  have axis (i) (hi : i ∈ U) := mem_filter.mp (mem_filter.mp hi).1
  have step (i z) (hi : i ∈ S) (hz : j z = j u) (wz : w z = w v)
      (nz : (R i).2 z ≠ 0) :
      i ∈ U ∧ (n z = n i ∨ n z = n i*l) := by
    obtain ⟨le,H⟩ := support i z nz
    have it : i ∈ T := mem_filter.mpr ⟨hi,le_antisymm (top i hi) (hz ▸ le)⟩
    have ep : w i = w v ∧ (n z = n i ∨ n z = n i*l) := by
      rcases H with h|h|⟨d,hd,nd,h⟩
      · exact ⟨by simpa only [w,h] using wz,Or.inl h⟩
      · refine ⟨?_,Or.inr h⟩
        unfold w at *
        rw [h,mul_comm,show l*n i = l^1*n i by simp,Nat.ordCompl_self_pow_mul _ _ hp] at wz
        exact wz
      · have gt : w i < w z := by
          unfold w
          rw [h,Nat.ordCompl_mul,(Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp).mpr (Or.inr nd)]
          exact lt_mul_of_one_lt_right (Nat.ordCompl_pos l (pos i).ne') hd
        exact ((bot i it).not_gt (gt.trans_eq wz)).elim
    exact ⟨mem_filter.mpr ⟨it,ep.1⟩,ep.2⟩
  rcases ok a b _ (cmp a b ha hb (low _ hb)) with ⟨z,hz,jz,nz⟩|⟨z,hz,jz,nz⟩
  · refine ⟨a,(axis a ha).1,z,nz,?_⟩
    intro i hi h
    obtain ⟨H,D⟩ := step i z hi (jz.trans (axis a ha).2)
      (by simpa only [w,hz] using (mem_filter.mp ha).2) h
    apply inj _ _ _ ((axis i H).2.trans (axis a ha).2.symm)
    rcases D with d|d
    · exact d.symm.trans hz
    · have hle : n a ≤ n i := by
        rw [cmp a i ha H (low _ H)]
        exact Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
      exact ((lt_mul_of_one_lt_right (pos i) hp.one_lt).not_ge (d ▸ (hz.trans_le hle))).elim
  · refine ⟨b,(axis b hb).1,z,nz,?_⟩
    intro i hi h
    have wz : w z = w v := by
      have hh := (mem_filter.mp hb).2
      unfold w at hh ⊢
      rw [hz,mul_comm,show l*n b = l^1*n b by simp,Nat.ordCompl_self_pow_mul _ _ hp]
      exact hh
    obtain ⟨H,D⟩ := step i z hi (jz.trans (axis b hb).2) wz h
    apply inj _ _ _ ((axis i H).2.trans (axis b hb).2.symm)
    rcases D with d|d
    · have hle : n i ≤ n b := by
        rw [cmp i b H hb (high _ H)]
        exact Nat.le_mul_of_pos_right _ (pow_pos hp.pos _)
      exact ((lt_mul_of_one_lt_right (pos b) hp.one_lt).not_ge (hz.symm.trans_le (d.trans_le hle))).elim
    exact mul_right_cancel₀ hp.ne_zero (d.symm.trans hz)
end II195
