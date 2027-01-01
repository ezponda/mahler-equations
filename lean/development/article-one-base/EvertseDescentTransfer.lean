import EvertsePartialBound
import EvertseDescentRelations

/-! Transport the two shorter estimates through a fixed relation on an
exceptional subspace. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators Classical

/-- An estimate at one fixed coordinate set, uniform over the chosen
places and over all tuples with no nonempty zero subsum there. -/
def PartialEstimate {I : Type} (S : Alphabet) (A : Finset I) (ε C : ℝ) : Prop :=
  ∀ (T : Finset (SelectedPlace S)) (x : I → ℤ), NonvanishingSubsums A x →
    C * maximaProduct A T x *
      (placeMaximum (none : SelectedPlace S) A x)^(-ε) ≤
      coordinateProduct S A x * totalProduct A T x

private theorem placeMaximum_mono {I : Type} {S : Alphabet} (v : SelectedPlace S)
    {A U : Finset I} (h : A ⊆ U) (x : I → ℤ) :
    placeMaximum v A x ≤ placeMaximum v U x :=
  placeMaximum_le v x (by unfold placeMaximum; positivity) fun i hi => placeMaximum_spec v x (h hi)

private theorem localMaximum_nonneg {I : Type} {S : Alphabet} (v : SelectedPlace S)
    (A : Finset I) (x : I → ℤ) : 0 ≤ placeMaximum v A x := by
  unfold placeMaximum
  positivity

private theorem maxima_pos {I : Type} {S : Alphabet} (hs : PrimeSet S)
    {A : Finset I} (hA : A.Nonempty) (T : Finset (SelectedPlace S)) (x : I → ℤ)
    (nz : ∀ i ∈ A, x i ≠ 0) : 0 < maximaProduct A T x := by
  exact prod_pos fun v _ => placeMaximum_pos hs v hA x nz

/-- Use a shorter estimate on the weighted part of the relation.
The constant is fixed independently of the integer tuple. -/
theorem weightedDescentEstimate {I : Type} {S : Alphabet} (hs : PrimeSet S)
    {A U : Finset I} (subset : A ⊆ U) (hA : A.Nonempty)
    (u : I → ℤ) (un : ∀ i ∈ A, u i ≠ 0) {d : ℕ} (dp : 0 < d)
    {η c : ℝ} (ηp : 0 < η) (cp : 0 < c) (short : PartialEstimate S A η c)
    (T : Finset (SelectedPlace S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : I → ℤ, NonvanishingSubsums U x →
      NonvanishingSubsums A (fun i => u i*x i) →
      (∑ i ∈ A, u i*x i) = (d : ℤ)*(∑ i ∈ U, x i) →
      C * maximaProduct A T x * (placeMaximum (none : SelectedPlace S) U x)^(-η) ≤
        coordinateProduct S A x * totalProduct U T x := by
  choose i hi minimal using fun v : SelectedPlace S =>
    exists_min_image A (fun i => placeValue v (u i : ℚ)) hA
  let m (v : SelectedPlace S) := placeValue v (u (i v) : ℚ)
  have mp (v : SelectedPlace S) : 0 < m v := placeValue_pos hs v (by exact_mod_cast un _ (hi v))
  let k := placeMaximum (none : SelectedPlace S) A u
  have kp : 0 < k := placeMaximum_pos hs none hA u un
  let D := (∏ v ∈ T, placeValue v (d : ℚ))
  have Dp : 0 < D := prod_pos fun v _ =>
    placeValue_pos hs v (by exact_mod_cast dp.ne')
  let F := coordinateProduct S A u * D
  have Fp : 0 < F := mul_pos
    (zero_lt_one.trans_le (coordinateProduct_ge_one _ hs A u un)) Dp
  let M := ∏ v ∈ T, m v
  have Mp : 0 < M := prod_pos fun v _ => mp v
  refine ⟨c * M * k^(-η) / F,by positivity,?_⟩
  intro x xn yn read
  let y (i : I) := u i*x i
  let H := placeMaximum (none : SelectedPlace S) U x
  let HY := placeMaximum (none : SelectedPlace S) A y
  have nz : ∀ i ∈ A, x i ≠ 0 := fun i hi => xn.nonzero (subset hi)
  have Hp : 0 < H := placeMaximum_pos hs none (hA.mono subset) x (fun _ hi => xn.nonzero hi)
  have HYp : 0 < HY := placeMaximum_pos hs none hA y (fun _ hi => yn.nonzero hi)
  have coord :
      coordinateProduct S A y = coordinateProduct S A u * coordinateProduct S A x := by
    unfold coordinateProduct
    simp_rw [y,Int.cast_mul,placeValue_mul hs,prod_mul_distrib]
  have totals : totalProduct A T y = D * totalProduct U T x := by
    unfold totalProduct
    rw [show (∑ i ∈ A, y i) = (d : ℤ)*(∑ i ∈ U,x i) from read]
    simp_rw [Int.cast_mul,placeValue_mul hs,prod_mul_distrib]
    rfl
  have maxlower (v : SelectedPlace S) : m v * placeMaximum v A x ≤ placeMaximum v A y := by
    obtain ⟨j,hj,hmax⟩ := placeMaximum_attained v hA x
    rw [hmax]
    calc
      _ ≤ placeValue v (u j : ℚ)*placeValue v (x j : ℚ) :=
        mul_le_mul_of_nonneg_right (minimal v j hj) (placeValue_nonneg v _)
      _ = placeValue v (y j : ℚ) := by simp [y,placeValue_mul hs]
      _ ≤ _ := placeMaximum_spec v y hj
  have ML : M * maximaProduct A T x ≤ maximaProduct A T y := by
    rw [maximaProduct,maximaProduct,show M = ∏ v ∈ T, m v from rfl,← prod_mul_distrib]
    exact prod_le_prod₀ (fun v _ => mul_nonneg (mp v).le (localMaximum_nonneg v A x))
      (fun v _ => maxlower v)
  have HYle : HY ≤ k*H := by
    apply placeMaximum_le _ _ (mul_nonneg kp.le Hp.le)
    intro i hi
    rw [show y i = u i*x i from rfl,Int.cast_mul,placeValue_mul hs]
    exact mul_le_mul (placeMaximum_spec none u hi) (placeMaximum_spec none x (subset hi))
      (placeValue_nonneg none _) kp.le
  have exp : k^(-η) * H^(-η) ≤ HY^(-η) := by
    rw [← Real.mul_rpow kp.le Hp.le]
    exact Real.rpow_le_rpow_of_nonpos HYp HYle (by linarith)
  have middle := short T y yn
  rw [coord,totals] at middle
  have h : c * (M * maximaProduct A T x) * (k^(-η) * H^(-η)) ≤
      c * maximaProduct A T y * HY^(-η) :=
    mul_le_mul (mul_le_mul_of_nonneg_left ML cp.le) exp (by positivity)
      (mul_nonneg cp.le (maxima_pos hs hA T y (fun i hi => yn.nonzero hi)).le)
  calc
    _ = (c * (M * maximaProduct A T x) * (k^(-η) * H^(-η))) / F := by ring
    _ ≤ (c * maximaProduct A T y * HY^(-η)) / F := div_le_div_of_nonneg_right h Fp.le
    _ ≤ ((coordinateProduct S A u * coordinateProduct S A x) * (D * totalProduct U T x)) / F :=
      div_le_div_of_nonneg_right middle Fp.le
    _ = (coordinateProduct S A x * totalProduct U T x) * F / F := by
      congr 1
      dsimp [F]
      ring
    _ = _ := mul_div_cancel_right₀ _ Fp.ne'

/-- Apply the shorter estimate to the complementary, unweighted
coordinates. The relation bounds their sum at each needed place by a
fixed multiple of the maximum on the first part. -/
theorem complementDescentEstimate {I : Type} {S : Alphabet} (hs : PrimeSet S)
    (U A : Finset I) (subset : A ⊆ U) (hA : A.Nonempty)
    (B : Finset I) (split : B = U \ A)
    (hB : B.Nonempty) (u : I → ℤ) {d : ℕ} (dp : 0 < d)
    {η c : ℝ} (ηp : 0 < η) (cp : 0 < c) (short : PartialEstimate S B η c)
    (T : Finset (SelectedPlace S)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : I → ℤ, NonvanishingSubsums U x →
      (∑ i ∈ A, u i*x i) = (d : ℤ)*(∑ i ∈ U, x i) →
      C * maximaProduct B T x * (placeMaximum (none : SelectedPlace S) U x)^(-η) ≤
        coordinateProduct S B x * maximaProduct A T x := by
  let K (v : SelectedPlace S) :=
    (1+∑ i ∈ A, placeValue v ((u i-(d:ℤ) : ℤ) : ℚ)) / placeValue v (d : ℚ)
  have dpv (v : SelectedPlace S) : 0 < placeValue v (d : ℚ) :=
    placeValue_pos hs v (by exact_mod_cast dp.ne')
  have Kp (v : SelectedPlace S) : 0 < K v := by
    apply div_pos _ (dpv v)
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => placeValue_nonneg v _)
  let F := ∏ v ∈ T, K v
  have Fp : 0 < F := prod_pos fun v _ => Kp v
  refine ⟨c/F,div_pos cp Fp,?_⟩
  intro x xn read
  have bsub : B ⊆ U := split ▸ sdiff_subset
  have BN : NonvanishingSubsums B x := fun J hJ hj => xn J (hJ.trans bsub) hj
  let H := placeMaximum (none : SelectedPlace S) U x
  let HB := placeMaximum (none : SelectedPlace S) B x
  have HBp : 0 < HB := placeMaximum_pos hs none hB x (fun _ hi => BN.nonzero hi)
  have exp : H^(-η) ≤ HB^(-η) :=
    Real.rpow_le_rpow_of_nonpos HBp (placeMaximum_mono none bsub x) (by linarith)
  have relation : (d : ℤ)*(∑ i ∈ B, x i) = ∑ i ∈ A, (u i-(d:ℤ))*x i := by
    have totals : (∑ i ∈ B,x i) + ∑ i ∈ A,x i = ∑ i ∈ U,x i := by rw [split,sum_sdiff subset]
    simp_rw [sub_mul,sum_sub_distrib,read,← mul_sum,← totals,mul_add,add_sub_cancel_right]
  have per (v : SelectedPlace S) :
      placeValue v ((∑ i ∈ B,x i : ℤ) : ℚ) ≤ K v * placeMaximum v A x := by
    let V := placeMaximum v A x
    let P := ∑ i ∈ A, placeValue v ((u i-(d:ℤ) : ℤ) : ℚ)
    have h : placeValue v (((d:ℤ)*(∑ i ∈ B,x i) : ℤ) : ℚ) ≤ P*V := by
      rw [relation,Int.cast_sum]
      apply (placeValue_sum_le hs v A _).trans
      rw [show P = ∑ i ∈ A, placeValue v ((u i-(d:ℤ) : ℤ) : ℚ) from rfl,sum_mul]
      apply sum_le_sum
      intro i hi
      rw [Int.cast_mul,placeValue_mul hs]
      exact mul_le_mul_of_nonneg_left (placeMaximum_spec v x hi) (placeValue_nonneg v _)
    rw [Int.cast_mul,Int.cast_natCast,placeValue_mul hs] at h
    change _ ≤ K v * V
    apply le_of_mul_le_mul_left _ (dpv v)
    calc
      _ ≤ P*V := h
      _ ≤ (1+P)*V := mul_le_mul_of_nonneg_right (by linarith) (localMaximum_nonneg v A x)
      _ = _ := by
        change (1+P)*V = placeValue v (d : ℚ)*(((1+P)/placeValue v (d : ℚ))*V)
        rw [← mul_assoc,← mul_div_assoc,mul_div_cancel_left₀ _ (dpv v).ne']
  have total : totalProduct B T x ≤ F * maximaProduct A T x := by
    unfold totalProduct maximaProduct
    rw [show F = ∏ v ∈ T,K v from rfl,← prod_mul_distrib]
    exact prod_le_prod₀ (fun v _ => placeValue_nonneg v _) (fun v _ => per v)
  have P := (coordinateProduct_ge_one S hs B x fun i hi => BN.nonzero hi)
  calc
    _ = (c * maximaProduct B T x * H^(-η))/F := by ring
    _ ≤ (c * maximaProduct B T x * HB^(-η))/F :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left exp (mul_nonneg cp.le (maxima_pos hs hB T x
          (fun i hi => BN.nonzero hi)).le)) Fp.le
    _ ≤ (coordinateProduct S B x * totalProduct B T x)/F :=
      div_le_div_of_nonneg_right (short T x BN) Fp.le
    _ ≤ (coordinateProduct S B x * (F * maximaProduct A T x))/F :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left total (zero_le_one.trans P)) Fp.le
    _ = _ := by field_simp [Fp.ne']

end ArticleI.Manuscript
