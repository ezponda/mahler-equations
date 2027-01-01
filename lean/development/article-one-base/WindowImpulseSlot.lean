import WindowLabelMatching
import WindowTaggedCover

/-! Impulse slots use a second application of the minimal-sum bound.
The exponent for their cost is independent of the global block cost. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

theorem outsideMass_of_smooth {S : Alphabet} {n : ℕ} (smooth : n.primeFactors ⊆ S) :
    outsideBandMass S n = 1 := by
  unfold outsideBandMass
  have empty : n.primeFactors.filter (fun p => p ∉ S) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact (mem_filter.mp hp).2 (smooth (mem_filter.mp hp).1)
  simp [empty]

variable {I M Y : Type} [Fintype I] [Fintype M] [Fintype Y]

omit [Fintype M] in
/-- At an impulse target the exact matched block has just the target
and the matched smooth dilation. A near shift is too large. A small
shift has too large a ratio height for this block of bounded cost. -/
theorem impulseSlotUnshifted (S : Alphabet) (N B : ℕ) (C₁ δ : ℝ)
    (δp : 0 < δ) (Bp : 0 < B)
    (finiteness : ∀ n : ℕ, n ≤ N+2 → PrimitiveBandFiniteness S (Fin n)) :
    ∀ᶠ L : ℝ in atTop, ∀ {J : ℕ} {a : I → S →₀ ℕ} {m : ℝ} {K : ℕ}
      (_cover : TaggedCoverAt S J a L δ m C₁ K)
      (w : WindowDegrees I M (WindowBoxTag S J I) Y) (pairing : w.Match)
      (e : WindowBoxTag S J I → ℕ) (i : I),
      w.target i = index S (a i) → L ≤ (w.target i : ℝ) →
      (w.target i).primeFactors ⊆ S →
      0 < w.mixed (pairing.copy i) → (w.mixed (pairing.copy i)).primeFactors ⊆ S →
      (pairing.used i).card ≤ N →
      (∀ k ∈ pairing.used i, k ∈ windowBoxPositions S J a δ m ∧ 0 < e k ∧ e k ≤ B ∧
        w.shift k = e k*windowBoxSize S a L δ m k) →
      pairing.used i = ∅ ∧ w.mixed (pairing.copy i) = w.target i := by
  have gap : (1-3*δ/4)+(δ/4+δ/4) < 1 := by linarith
  have grow := (tendsto_rpow_atTop (show 0 < δ/4 by positivity)).eventually_ge_atTop ((B:ℝ)^N)
  filter_upwards [windowUniformBlockRatios S (N+2) finiteness (δ/4) (δ/4)
    (by positivity) (by positivity),windowSizeRatioExclusion ((B:ℝ)*C₁) 1 (1-3*δ/4)
      (δ/4+δ/4) gap,grow,eventually_gt_atTop (1:ℝ)] with L ht sep room large
  intro J a m K cover w pairing e i target band smooth mixedPos mixedSmooth length shifts
  let T := WindowDegrees.targetBlockLabels (Y := Y) i (pairing.copy i) (pairing.used i)
  let X := pairing.used i
  let d (k : WindowTermLabel I M (WindowBoxTag S J I) Y) := outsideBandMass S (w.signed k).natAbs
  have shape : T = insert (.target i) (insert (.mixed (pairing.copy i))
      (X.image WindowTermLabel.shift)) := by ext z; simp [T,X,WindowDegrees.targetBlockLabels]
  have size : T.card ≤ N+2 := by
    rw [shape]
    have s₁ := Finset.card_insert_le (s := X.image (WindowTermLabel.shift (J := I) (M := M) (Y := Y))) (pairing.copy i |> WindowTermLabel.mixed)
    have s₂ := Finset.card_insert_le (s := insert (WindowTermLabel.mixed (pairing.copy i))
      (X.image (WindowTermLabel.shift (J := I) (M := M) (Y := Y)))) (WindowTermLabel.target i)
    have sc : (X.image (WindowTermLabel.shift (J := I) (M := M) (Y := Y))).card ≤ N :=
      card_image_le.trans length
    omega
  have tp : 0 < w.target i := by
    by_contra! h
    have e : w.target i = 0 := by omega
    rw [e,Nat.cast_zero] at band
    linarith
  have nz : ∀ z ∈ T, w.signed z ≠ 0 := by
    intro z hz
    rw [shape] at hz
    rcases mem_insert.mp hz with rfl|hz
    · change (w.target i : ℤ) ≠ 0
      exact_mod_cast tp.ne'
    rcases mem_insert.mp hz with rfl|hz
    · change -(w.mixed (pairing.copy i) : ℤ) ≠ 0
      exact_mod_cast neg_ne_zero.mpr (Int.natCast_ne_zero.mpr mixedPos.ne')
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      change -(w.shift k:ℤ) ≠ 0
      exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (pairing.activeShift i k hk).ne')
  have cost : ∏ z ∈ T, d z ≤ B^N := by
    rw [shape,prod_insert (by simp),prod_insert (by simp)]
    have t1 : d (.target i) = 1 := by
      exact outsideMass_of_smooth (by simpa only [WindowDegrees.signed,Int.natAbs_natCast] using smooth)
    have t2 : d (.mixed (pairing.copy i)) = 1 := by
      exact outsideMass_of_smooth (by simpa only [WindowDegrees.signed,Int.natAbs_neg,
        Int.natAbs_natCast] using mixedSmooth)
    rw [t1,t2,one_mul,one_mul]
    rw [prod_image (by intro k _ l _ eq; cases eq; rfl)]
    calc
      _ ≤ ∏ _k ∈ X, B := by
        apply Finset.prod_le_prod
        intro k hk
        obtain ⟨present,ep,eb,eq⟩ := shifts k hk
        change outsideBandMass S (-(w.shift k:ℤ)).natAbs ≤ B
        rw [Int.natAbs_neg,Int.natAbs_natCast,eq,
          windowOutsideMassMultiply S ep (cover.positive k present) (cover.smooth k present)]
        exact (windowOutsideMassLe S ep).trans eb
      _ ≤ B^N := by
        rw [prod_const]
        exact Nat.pow_le_pow_right Bp length
  have mass : ((∏ z ∈ T, outsideBandMass S (w.signed z).natAbs : ℕ) : ℝ) ≤ L^(δ/4) := by
    exact (show ((∏ z ∈ T, d z : ℕ) : ℝ) ≤ (B:ℝ)^N by exact_mod_cast cost).trans room
  have ratios := ht w.signed T size nz (pairing.minimal i) mass
  have empty : X = ∅ := by
    by_contra h
    obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr h
    obtain ⟨present,ep,eb,eq⟩ := shifts k hk
    have smallShift : w.shift k ≤ w.target i := by
      have le : w.shift k ≤ ∑ j ∈ X, w.shift j :=
        single_le_sum (fun j _ => Nat.zero_le (w.shift j)) hk
      have rel : w.target i = w.mixed (pairing.copy i) + ∑ j ∈ X, w.shift j := pairing.block i
      exact le.trans (by omega)
    cases k with
    | inr j =>
      have nj : j ∈ (univ : Finset (I × S)).filter (fun j => 0 < a j.1 j.2) :=
        inr_mem_disjSum.mp present
      have tooBig := (cover.nearSize j.1 j.2 (mem_filter.mp nj).2).1 i
      have tooBigNat : index S (a i) < windowBoxSize (J := J) S a L δ m (.inr j) := by exact_mod_cast tooBig
      rw [target] at smallShift
      rw [eq] at smallShift
      exact (tooBigNat.trans_le (Nat.le_mul_of_pos_left _ ep)).not_ge smallShift
    | inl c =>
      have signed : w.signed (.shift (.inl c)) ≠ 0 := by
        change -(w.shift (.inl c):ℤ) ≠ 0
        exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (pairing.activeShift i _ hk).ne')
      have bound : ((w.signed (.shift (.inl c))).natAbs:ℝ) ≤
          ((B:ℝ)*C₁)*L^(1-3*δ/4) := by
        change ((-(w.shift (.inl c) : ℤ)).natAbs:ℝ) ≤ _
        rw [Int.natAbs_neg,Int.natAbs_natCast,eq,Nat.cast_mul,mul_assoc]
        exact mul_le_mul (by exact_mod_cast eb) (cover.smallSize c present).2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hi : L^(1:ℝ) ≤ ((w.signed (.target i)).natAbs:ℝ) := by
        simpa [WindowDegrees.signed] using band
      have both := sep _ _ hi signed bound
      exact both.not_ge (ratios _ (by simp [shape]) _ (by simp [shape,hk]))
  exact ⟨empty,by simpa [X,empty] using (pairing.block i).symm⟩

end ArticleI.Manuscript
