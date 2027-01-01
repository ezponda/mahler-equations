import ArticleOne.I4DescensoStepE
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Filter Mesh
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J Q budget : ℕ} {ρ δ m : ℝ}

theorem shifts (M : Mesh S J Q δ ρ m) (cat : Catalogue S budget (boxes S J)) (qp : 0 < Q) :
    let B := (∏ p ∈ S, p^(boxes S J+1))*(budget+1)
    ∃ T : Finset ℕ, T.card ≤ (B+1)^Fintype.card (Tag S J) ∧
      ∀ n, coeff n (M.filterSide cat true) ≠ 0 → n ∈ T := by
  intro B
  let A := M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = true)
  let weight := fun e : Tag S J → Fin (B+1) => ∑ j ∈ A, (e j).val*M.H j
  refine ⟨univ.image weight,card_image_le.trans (by simp),?_⟩
  intro n nz
  obtain ⟨y,sum,good⟩ := extract A _ n nz
  have cap (j) (hj : j ∈ A) : y j / M.H j < B+1 := by
    have hp : 0 < M.H j := by
      exact_mod_cast (show (0:ℝ) < M.H j from lt_of_lt_of_le (by positivity) (M.high j (mem_filter.mp hj).1))
    have bound : y j ≤ B*M.H j :=
      (Wsupport (good j hj)).2.trans (Nat.mul_le_mul_right _ (cat.good _ hp).2.1)
    rw [Nat.div_lt_iff_lt_mul hp, Nat.succ_mul]
    omega
  let e : Tag S J → Fin (B+1) := fun j => if hj : j ∈ A then ⟨_,cap j hj⟩ else 0
  refine mem_image.mpr ⟨e,mem_univ _,?_⟩
  unfold weight
  rw [← sum]
  apply sum_congr rfl
  intro j hj
  simpa [e,hj] using Nat.div_mul_cancel (Wsupport (good j hj)).1

theorem discardE (M : Mesh S J Q δ ρ m) (cat : Catalogue S budget (boxes S J))
    (L : Columns S I) (i : I) (e : L.f i = 0) (T : Finset ℕ)
    (support : ∀ n, coeff n (M.filterSide cat true) ≠ 0 → n ∈ T)
    (u : ℕ) (le : u ≤ Q)
    (avoid : ∀ a ∈ T, ∀ s ∈ Plan.allowed S (Q^2), u*Q ≠ a+s) :
    coeff (u*Q) (M.filterSide cat true * M.plus L i) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  intro z hz
  have eq := mem_antidiagonal.mp hz
  by_contra nz
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp nz
  rw [eCoeff L M i e] at b
  split at b
  · next valid =>
    apply avoid _ (support _ a) z.2 _ eq.symm
    have bound : u*Q ≤ Q^2 := by rw [sq]; exact Nat.mul_le_mul_right _ le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp valid.1).2⟩
  · contradiction

theorem firstTest (M : Mesh S J Q δ ρ m) (cat : Catalogue S budget (boxes S J))
    (qp : 0 < Q) :
    let B := (∏ p ∈ S, p^(boxes S J+1))*(budget+1)
    ∃ bad : Finset ℕ, bad.card ≤ (B+1)^Fintype.card (Tag S J)*(Plan.allowed S (Q^2)).card ∧
      ∀ u ≤ Q, u ∉ bad → ∀ (L : Columns S I) (i : I), L.f i = 0 →
        coeff (u*Q) (M.filterSide cat true * M.plus L i) = 0 := by
  intro B
  obtain ⟨T,small,supp⟩ := shifts M cat qp
  refine ⟨(T ×ˢ Plan.allowed S (Q^2)).image (fun z => (z.1+z.2)/Q),
    card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul_right _ small),?_⟩
  intro u le hu L i e
  apply discardE M cat L i e T supp u le
  intro a ha s hs eq
  apply hu
  refine mem_image.mpr ⟨(a,s),mem_product.mpr ⟨ha,hs⟩,?_⟩
  change (a+s)/Q = u
  rw [← eq,Nat.mul_div_cancel _ qp]
end
end I4Descenso
