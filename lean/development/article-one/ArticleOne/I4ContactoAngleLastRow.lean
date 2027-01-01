import ArticleOne.I4ContactoAngleRegular
open Real Finset
open scoped Classical
namespace I4Contacto.Angles

/-- At the last differing row, the coordinate gap dominates all preceding rows. -/
theorem lastRow {ι κ τ : Type} [Fintype ι] (level : ι ↪ ℕ) (u v : ι → κ) (ne : u ≠ v)
    (w : κ → τ → ℝ) (E : ℕ → ℝ) {Δ Z B margin : ℝ} (pZ : 0 ≤ Z)
    (pE : ∀ i, 0 ≤ E i) (pB : 0 ≤ B)
    (rangeW : ∀ i p, 0 ≤ w i p ∧ w i p ≤ 1)
    (distinct : ∀ i j, i ≠ j → ∃ p, Δ ≤ |w i p-w j p|)
    (large : ∀ j, (∃ i : ι, level i = j ∧ u i ≠ v i) →
      (∀ i : ι, level i > j → u i = v i) →
      (∑ k ∈ range j, E k)*Z + 2*Fintype.card ι*B + margin < E j*Z*Δ)
    (val : ι → κ → τ → ℝ)
    (approx : ∀ i k p, |val i k p-E (level i)*Z*w k p| ≤ B) :
    ∃ p, margin < |(∑ i, val i (u i) p)-(∑ i, val i (v i) p)| := by
  let T := univ.filter fun i => u i ≠ v i
  have non : T.Nonempty := by
    obtain ⟨i,hi⟩ : ∃ i, u i ≠ v i := by
      by_contra! h
      exact ne (funext h)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,mx⟩ := exists_max_image T level non
  have higher (i : ι) (h : level j < level i) : u i = v i := by
    by_contra m
    exact h.not_ge (mx i (mem_filter.mpr ⟨mem_univ _,m⟩))
  obtain ⟨p,hp⟩ := distinct _ _ (mem_filter.mp hj).2
  let f (i : ι) := val i (u i) p-val i (v i) p
  let g (i : ι) := E (level i)*Z*(w (u i) p-w (v i) p)
  have diff (i : ι) : |f i-g i| ≤ 2*B := by
    have e : f i-g i = (val i (u i) p-E (level i)*Z*w (u i) p)-
      (val i (v i) p-E (level i)*Z*w (v i) p) := by dsimp [f,g];ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [approx i (u i) p,approx i (v i) p])
  have lower : E (level j)*Z*Δ ≤ |g j| := by
    unfold g
    rw [abs_mul,abs_of_nonneg (mul_nonneg (pE _) pZ)]
    exact mul_le_mul_of_nonneg_left hp (mul_nonneg (pE _) pZ)
  let L : Finset ι := univ.filter fun i => level i < level j
  have gBound : |∑ i ∈ L, g i| ≤ (∑ k ∈ range (level j), E k)*Z := by
    have each (i : ι) : |g i| ≤ E (level i)*Z := by
      have u₀ := rangeW (u i) p
      have v₀ := rangeW (v i) p
      have h : |w (u i) p-w (v i) p| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
      unfold g
      rw [abs_mul,abs_of_nonneg (mul_nonneg (pE _) pZ)]
      exact mul_le_of_le_one_right (mul_nonneg (pE _) pZ) h
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => each i)).trans ?_)
    rw [← sum_mul,← sum_image (f:=E) (fun _ _ _ _ e => level.injective e)]
    exact mul_le_mul_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (fun k hk => by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        exact mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ => pE _)) pZ
  have sumg : ∑ i, g i = g j + ∑ i ∈ L, g i := by
    rw [← sum_insert (show j ∉ L by simp [L])]
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    have ne' : i ≠ j := by rintro rfl; exact hi (mem_insert_self _ _)
    have nl : ¬ level i < level j := fun h => hi (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
    have lt : level j < level i := lt_of_le_of_ne (le_of_not_gt nl) (fun e => ne' (level.injective e.symm))
    simp [g,higher i lt]
  have sumerr : |(∑ i, f i)-(∑ i, g i)| ≤ 2*Fintype.card ι*B := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => diff i)).trans ?_)
    simp [nsmul_eq_mul]
    ring_nf
    rfl
  have tri := abs_sub (∑ i, f i) ((∑ i, f i)-g j)
  rw [sub_sub_cancel] at tri
  have err := abs_add_le ((∑ i, f i)-(∑ i, g i)) (∑ i ∈ L, g i)
  rw [show (∑ i, f i)-(∑ i, g i)+(∑ i ∈ L, g i)=(∑ i, f i)-g j by rw [sumg];ring] at err
  refine ⟨p,?_⟩
  rw [← sum_sub_distrib]
  change margin < |∑ i, f i|
  linarith [large (level j) ⟨j,rfl,(mem_filter.mp hj).2⟩ higher]
