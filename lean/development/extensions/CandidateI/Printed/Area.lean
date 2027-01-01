import ArticleOne.I4ContactoAngleAtlasArea
import ArticleOne.I4ContactoAnglePackingNormalize
import ArticleOne.I4ContactoAngleAreaThreshold

/-!
# Lemma 7.2 (`area`): uncovered area for disjoint triangles

Article I, Section 7.2 (`phases.tex`, lines 169 to 178). A positive triangle is
`{(x, y) : x ≤ a, y ≤ b, x + y ≥ c}`, with leg `a + b - c > 0`. The development proves an explicit
inequality for triangles inside a window with closed disjointness
(`I4Contacto.Angles.packingNormalize`). Here the printed statement is deduced from it: the triangles
are shrunk a little, cut at the upper side of the window and translated.
-/

set_option autoImplicit false

open I4Contacto I4Contacto.Angles MeasureTheory Set
open scoped ENNReal Classical

noncomputable section
namespace CandidateI.Printed

/-- The positive triangle `x ≤ a`, `y ≤ b`, `x + y ≥ c`. -/
def triangle (a b c : ℝ) : Set (ℝ × ℝ) := {z | z.1 ≤ a ∧ z.2 ≤ b ∧ c ≤ z.1 + z.2}

theorem stripX (s D a : ℝ) :
    area (Icc (a - s) a ×ˢ Icc 0 D) = ENNReal.ofReal s * ENNReal.ofReal D := by
  rw [area, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  congr 2 <;> ring

theorem stripY (s W b : ℝ) :
    area (Icc 0 W ×ˢ Icc (b - s) b) = ENNReal.ofReal W * ENNReal.ofReal s := by
  rw [area, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  congr 2 <;> ring

/-- The bookkeeping between the uncovered area for the given triangles and for the shrunk and cut
triangles: the difference lies in the strip of height `η W / 2` at the top of the window and in three
strips of width `s` for each triangle. -/
theorem uncovered_sub {ι : Type} {W D h s : ℝ} (u : Finset ι) (a b l : ι → ℝ)
    (_hs : 0 < s) (hh : 6 * s ≤ h) (retained : ∀ i ∈ u, h ≤ l i) :
    (rectOpen 0 0 W D \ ⋃ i ∈ u.filter (fun i =>
        h / 2 ≤ l i - 3 * s - (b i - s - min (b i - s) D) ∧ 0 ≤ a i - s ∧ 0 ≤ min (b i - s) D),
      triXY (a i - s) (min (b i - s) D) (l i - 3 * s - (b i - s - min (b i - s) D))) ⊆
    (rectOpen 0 0 W D \ ⋃ i ∈ u, triXY (a i) (b i) (l i)) ∪
      (Icc 0 W ×ˢ Icc (D - h / 2) D ∪ ⋃ i ∈ u, (Icc (a i - s) (a i) ×ˢ Icc 0 D ∪
        (Icc 0 W ×ˢ Icc (b i - s) (b i) ∪ cell 0 W (a i + b i - l i + s / 2) s))) := by
  rintro ⟨x, y⟩ ⟨mem, free⟩
  obtain ⟨⟨x0, xW⟩, ⟨y0, yD⟩⟩ := mem
  simp only [zero_add] at x0 xW y0 yD
  by_cases T : (x, y) ∈ ⋃ i ∈ u, triXY (a i) (b i) (l i)
  swap
  · exact Or.inl ⟨⟨⟨x0, by simpa using xW⟩, ⟨y0, by simpa using yD⟩⟩, T⟩
  right
  obtain ⟨i, hi, xa, yb, low⟩ := mem_iUnion₂.mp T
  simp only at xa yb low
  by_cases c1 : a i - s ≤ x
  · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, Or.inl ⟨⟨c1, xa⟩, ⟨y0.le, yD.le⟩⟩⟩)
  by_cases c2 : b i - s ≤ y
  · exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, Or.inr (Or.inl ⟨⟨x0.le, xW.le⟩, ⟨c2, yb⟩⟩)⟩)
  by_cases c3 : x + y ≤ a i + b i - l i + s
  · refine Or.inr (mem_iUnion₂.mpr ⟨i, hi, Or.inr (Or.inr ⟨⟨x0.le, ?_⟩, ⟨?_, ?_⟩⟩)⟩)
    · simpa using xW.le
    · change a i + b i - l i + s / 2 - s / 2 ≤ x + y
      linarith
    · change x + y ≤ a i + b i - l i + s / 2 + s / 2
      linarith
  push Not at c1 c2 c3
  left
  refine ⟨⟨x0.le, xW.le⟩, ⟨?_, yD.le⟩⟩
  change D - h / 2 ≤ y
  by_contra low'
  push Not at low'
  have yb' : y ≤ min (b i - s) D := le_min c2.le yD.le
  have leg : h / 2 ≤ l i - 3 * s - (b i - s - min (b i - s) D) := by
    rcases le_total (b i - s) D with e | e
    · rw [min_eq_left e]
      linarith [retained i hi]
    · rw [min_eq_right e]
      linarith
  refine free (mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, leg, by linarith, y0.le.trans yb'⟩,
    c1.le, yb', ?_⟩)
  change a i - s + min (b i - s) D - (l i - 3 * s - (b i - s - min (b i - s) D)) ≤ x + y
  linarith

/-- Lemma 7.2 for small `t = η W`, in terms of legs. -/
theorem area_small : ∃ (K : ℕ) (lam eta₁ c : ℝ), 1 < K ∧ 0 < lam ∧ lam < 1 ∧ 0 < eta₁ ∧ eta₁ ≤ 1 ∧
    0 < c ∧ ∀ (W η : ℝ), 0 < W → 0 < η → η < eta₁ → ∀ {ι : Type} (u : Finset ι) (a b l : ι → ℝ),
      (∀ i ∈ u, η * W ≤ l i) → (∀ i ∈ u, a i ≤ W ∧ -lam * W ≤ a i - l i) →
      (∀ i ∈ u, ∀ j ∈ u, i ≠ j →
        Disjoint (triInterior (a i) (b i) (l i)) (triInterior (a j) (b j) (l j))) →
      ENNReal.ofReal (c * W ^ 2 * η ^ (1 - beta)) ≤
        area (rectOpen 0 0 W (K * W) \ ⋃ i ∈ u, triXY (a i) (b i) (l i)) := by
  let g := 1 - beta
  have pg : 0 < g := sub_pos.mpr betaLtOne
  have hg : g < 1 := by unfold g; linarith [betaPos]
  have entropy : (2 : ℝ) ^ (2 - g) = 3 := by
    rw [show 2 - g = 1 + beta by unfold g; ring]
    exact entropyIdentity
  have pC : 0 < packingConstant g := by
    unfold packingConstant
    have q : 0 < (1 - (2 : ℝ) ^ (-(1 - g)))⁻¹ := inv_pos.mpr (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)))
    have T := thinConstantPos hg
    have l := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  obtain ⟨K, lam, eta₀, c₀, k, pLam, lam1, pη, pc, choice⟩ := chooseAreaConstants pC hg
  let r := (1 / 2 : ℝ) ^ g
  have pr : 0 < r := by unfold r; positivity
  let e₂ := (c₀ * r / 2) ^ (1 / beta)
  have pe₂ : 0 < e₂ := by unfold e₂; positivity
  refine ⟨K, lam, min 1 (min eta₀ e₂), c₀ * r / 2, k, pLam, lam1, by positivity, min_le_left _ _,
    by positivity, ?_⟩
  intro W η pW pη' small ι u a b l retained inside disjoint
  have η1 : η < 1 := small.trans_le (min_le_left _ _)
  have η0 : η < eta₀ := small.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have η2 : η < e₂ := small.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have pK : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_lt_one.trans k)
  let D := (K : ℝ) * W
  have pD : 0 < D := mul_pos pK pW
  let X := c₀ * W ^ 2 * (η / 2) ^ g
  have pX : 0 < X := by unfold X; positivity
  have half : (η / 2) ^ g = r * η ^ g := by
    rw [show η / 2 = 1 / 2 * η by ring, Real.mul_rpow (by norm_num) pη'.le]
  -- the top strip
  have top : W * (η * W / 2) ≤ X / 4 := by
    have pw : η ^ beta ≤ c₀ * r / 2 := by
      have := Real.rpow_le_rpow pη'.le η2.le betaPos.le
      unfold e₂ at this
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel betaPos.ne', Real.rpow_one] at this
    have split : η = η ^ g * η ^ beta := by
      rw [← Real.rpow_add pη', show g + beta = 1 by unfold g; ring, Real.rpow_one]
    have le : η ≤ η ^ g * (c₀ * r / 2) := by
      conv_lhs => rw [split]
      exact mul_le_mul_of_nonneg_left pw (by positivity)
    have := mul_le_mul_of_nonneg_left le (show 0 ≤ W ^ 2 / 2 by positivity)
    unfold X
    rw [half]
    nlinarith only [this]
  let n : ℝ := u.card
  have pn : 0 ≤ n := Nat.cast_nonneg _
  let s := min (η * W / 6) (X / (4 * (n + 1) * (D + 2 * W)))
  have ps : 0 < s := lt_min (by positivity) (by positivity)
  have s6 : 6 * s ≤ η * W := by linarith [min_le_left (η * W / 6) (X / (4 * (n + 1) * (D + 2 * W)))]
  have strips : n * (s * D + (W * s + s * W)) ≤ X / 4 := by
    have h := (le_div_iff₀ (by positivity)).mp
      (min_le_right (η * W / 6) (X / (4 * (n + 1) * (D + 2 * W))))
    change s * (4 * (n + 1) * (D + 2 * W)) ≤ X at h
    have : 0 ≤ s * (D + 2 * W) := by positivity
    nlinarith only [h, this]
  let b' : ι → ℝ := fun i => min (b i - s) D
  let l' : ι → ℝ := fun i => l i - 3 * s - (b i - s - b' i)
  let u' := u.filter fun i => η * W / 2 ≤ l' i ∧ 0 ≤ a i - s ∧ 0 ≤ b' i
  have b'le (i : ι) : b' i ≤ b i - s := min_le_left _ _
  have shrink (i : ι) : triXY (a i + lam * W - s) (b' i) (l' i) ⊆
      {z | (z.1 - lam * W, z.2) ∈ triInterior (a i) (b i) (l i)} := by
    rintro ⟨x, y⟩ ⟨h1, h2, h3⟩
    simp only [l'] at h1 h2 h3
    have := b'le i
    refine ⟨?_, ?_, ?_⟩
    · change x - lam * W < a i
      linarith
    · change y < b i
      linarith
    · change a i + b i - l i < x - lam * W + y
      linarith
  have norm := packingNormalize (lam := lam) (eta := η / 2) (y := 0) (W := W) (g := g) (K := K)
    (Nat.zero_lt_one.trans k) pW pLam lam1.le (by positivity) (by linarith) pg hg entropy u'
    (fun i => a i + lam * W - s) b' l'
    (fun i hi => by
      have := (Finset.mem_filter.mp hi).2.1
      linarith)
    (fun i hi => by
      obtain ⟨hu, h1, h2, h3⟩ := Finset.mem_filter.mp hi
      obtain ⟨i1, i2⟩ := inside i hu
      have := b'le i
      refine ⟨by linarith, by linarith, h3, ?_, ?_⟩
      · rw [zero_add]
        exact min_le_right _ _
      · simp only [l']
        linarith)
    (by
      intro i hi j hj ne
      refine Set.disjoint_left.mpr fun z h1 h2 => ?_
      exact Set.disjoint_left.mp (disjoint i (Finset.mem_filter.mp hi).1 j
        (Finset.mem_filter.mp hj).1 ne) (shrink i h1) (shrink j h2))
  have low := choice (η / 2) _ (by positivity) (by linarith) norm
  -- the translated set
  let N : Set (ℝ × ℝ) := rectOpen 0 0 W D \ ⋃ i ∈ u', triXY (a i - s) (b' i) (l' i)
  have trans : complement (lam * W) 0 W D u' (fun i => a i + lam * W - s) b' l' =
      (fun h : ℝ × ℝ => (-(lam * W), (0 : ℝ)) + h) ⁻¹' N := by
    ext ⟨x, y⟩
    have tri (i : ι) : (x, y) ∈ triXY (a i + lam * W - s) (b' i) (l' i) ↔
        ((-(lam * W), (0 : ℝ)) + (x, y)) ∈ triXY (a i - s) (b' i) (l' i) := by
      simp only [triXY, mem_ofPred_eq, Prod.mk_add_mk, zero_add]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨by linarith, h2, by linarith⟩
    have rect : (x, y) ∈ rectOpen (lam * W) 0 W D ↔
        ((-(lam * W), (0 : ℝ)) + (x, y)) ∈ rectOpen 0 0 W D := by
      simp only [rectOpen, mem_prod, mem_Ioo, Prod.mk_add_mk, zero_add]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> refine ⟨⟨by linarith, by linarith⟩, h3⟩
    simp only [complement, N, mem_sdiff, mem_preimage, rect, mem_iUnion₂, tri]
  have same : area (complement (lam * W) 0 W D u' (fun i => a i + lam * W - s) b' l') = area N := by
    rw [trans]
    unfold area
    exact measure_preimage_add _ _ _
  have finite : area N ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (sdiff_subset : N ⊆ rectOpen 0 0 W D))
    rw [area, rectOpen, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  change c₀ ≤ (area (complement (lam * W) 0 W D u' (fun i => a i + lam * W - s) b' l')).toReal /
    (W ^ 2 * (η / 2) ^ g) at low
  rw [same, le_div_iff₀ (by positivity)] at low
  have lower : ENNReal.ofReal X ≤ area N := by
    rw [← ENNReal.ofReal_toReal finite]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) low)
    unfold X
    ring
  -- the comparison
  let T : Set (ℝ × ℝ) := rectOpen 0 0 W D \ ⋃ i ∈ u, triXY (a i) (b i) (l i)
  have upper : area N ≤ area T + ENNReal.ofReal (X / 2) := by
    refine (measure_mono (uncovered_sub (W := W) (D := D) (h := η * W) u a b l ps s6 retained)).trans
      ((measure_union_le _ _).trans (add_le_add_right ?_ _))
    refine (measure_union_le _ _).trans ?_
    have one : area (Icc 0 W ×ˢ Icc (D - η * W / 2) D) ≤ ENNReal.ofReal (X / 4) := by
      rw [stripY, ← ENNReal.ofReal_mul pW.le]
      exact ENNReal.ofReal_le_ofReal top
    have two : area (⋃ i ∈ u, (Icc (a i - s) (a i) ×ˢ Icc 0 D ∪
        (Icc 0 W ×ˢ Icc (b i - s) (b i) ∪ cell 0 W (a i + b i - l i + s / 2) s))) ≤
        ENNReal.ofReal (X / 4) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have each (i : ι) : area (Icc (a i - s) (a i) ×ˢ Icc 0 D ∪
          (Icc 0 W ×ˢ Icc (b i - s) (b i) ∪ cell 0 W (a i + b i - l i + s / 2) s)) ≤
          ENNReal.ofReal (s * D + (W * s + s * W)) := by
        refine (measure_union_le _ _).trans ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity), stripX,
          ENNReal.ofReal_mul ps.le]
        refine add_le_add_right ((measure_union_le _ _).trans ?_) _
        rw [ENNReal.ofReal_add (by positivity) (by positivity), stripY, cellArea,
          ENNReal.ofReal_mul pW.le, ENNReal.ofReal_mul ps.le]
      refine (Finset.sum_le_sum fun i _ => each i).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal strips
    refine (add_le_add one two).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have final : ENNReal.ofReal (X / 2) ≤ area T := by
    have h := lower.trans upper
    rw [show X = X / 2 + X / 2 by ring, ENNReal.ofReal_add (by positivity) (by positivity),
      show X / 2 + X / 2 = X by ring] at h
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h
  refine le_trans (le_of_eq ?_) final
  congr 1
  unfold X
  rw [half]
  ring

/-- **Lemma 7.2 (`area`).** There are absolute constants `K₀ > 1` and `0 < λ₀ < 1` with the following
property. Let `W > 0`, `D₀ = K₀ W` and `0 < t ≤ W`. Let finitely many positive triangles with
disjoint interiors lie in `-λ₀ W ≤ x ≤ W`, and retain only those of leg at least `t`. Then the area
`A(t)` of `[0, W] × [0, D₀]` not covered by the retained triangles satisfies
`A(t) ≥ C W D₀ (t/W)^γ`, `γ = 2 - log₂ 3`, with an absolute constant `C > 0`.
Uses: none. -/
theorem area_printed : ∃ (K₀ lam₀ C : ℝ), 1 < K₀ ∧ 0 < lam₀ ∧ lam₀ < 1 ∧ 0 < C ∧
    ∀ (W t : ℝ), 0 < W → 0 < t → t ≤ W → ∀ {ι : Type} (u : Finset ι) (a b c : ι → ℝ),
      (∀ i ∈ u, 0 < a i + b i - c i) →
      (∀ i ∈ u, ∀ i' ∈ u, i ≠ i' →
        Disjoint (interior (triangle (a i) (b i) (c i))) (interior (triangle (a i') (b i') (c i')))) →
      (∀ i ∈ u, ∀ z ∈ triangle (a i) (b i) (c i), -lam₀ * W ≤ z.1 ∧ z.1 ≤ W) →
      ENNReal.ofReal (C * (W * (K₀ * W)) * (t / W) ^ (2 - Real.log 3 / Real.log 2)) ≤
        volume ((Icc 0 W ×ˢ Icc 0 (K₀ * W)) \
          ⋃ i ∈ u.filter fun i => t ≤ a i + b i - c i, triangle (a i) (b i) (c i)) := by
  obtain ⟨K, lam, eta₁, c₁, k, pLam, lam1, pe, e1, pc, main⟩ := area_small
  have pK : (0 : ℝ) < K := by exact_mod_cast (Nat.zero_lt_one.trans k)
  have γ : 2 - Real.log 3 / Real.log 2 = 1 - beta := by unfold beta; ring
  have pg : 0 < 1 - beta := sub_pos.mpr betaLtOne
  let m := (eta₁ / 2) ^ (1 - beta)
  have pm : 0 < m := by unfold m; positivity
  have m1 : m ≤ 1 := Real.rpow_le_one (by positivity) (by linarith) pg.le
  refine ⟨K, lam, c₁ * m / K, by exact_mod_cast k, pLam, lam1, by positivity, ?_⟩
  intro W t pW pt tW ι u a b c leg disjoint inside
  rw [γ]
  -- the size used for the retained triangles
  let η := min (t / W) (eta₁ / 2)
  have pη : 0 < η := lt_min (by positivity) (by positivity)
  have ηt : η * W ≤ t := by
    have := mul_le_mul_of_nonneg_right (min_le_left (t / W) (eta₁ / 2)) pW.le
    rwa [div_mul_cancel₀ _ pW.ne'] at this
  let v := u.filter fun i => t ≤ a i + b i - c i
  have same (i : ι) : triXY (a i) (b i) (a i + b i - c i) = triangle (a i) (b i) (c i) := by
    ext z
    simp only [triXY, triangle, mem_ofPred_eq, sub_sub_cancel]
  have open' (i : ι) : triInterior (a i) (b i) (a i + b i - c i) ⊆
      interior (triangle (a i) (b i) (c i)) := by
    refine interior_maximal ?_ ?_
    · rintro z ⟨h1, h2, h3⟩
      rw [sub_sub_cancel] at h3
      exact ⟨h1.le, h2.le, h3.le⟩
    · exact (isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_snd continuous_const).inter
          (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))
  have h := main W η pW pη ((min_le_right _ _).trans_lt (by linarith)) v a b
    (fun i => a i + b i - c i) (fun i hi => ηt.trans (Finset.mem_filter.mp hi).2)
    (fun i hi => by
      have hu := (Finset.mem_filter.mp hi).1
      have pos := leg i hu
      have h1 := inside i hu (a i, b i) ⟨le_rfl, le_rfl, by change c i ≤ a i + b i; linarith⟩
      have h2 := inside i hu (c i - b i, b i)
        ⟨by change c i - b i ≤ a i; linarith, le_rfl, by change c i ≤ c i - b i + b i; linarith⟩
      refine ⟨h1.2, ?_⟩
      have := h2.1
      change -lam * W ≤ c i - b i at this
      linarith)
    (fun i hi j hj ne => (disjoint i (Finset.mem_filter.mp hi).1 j
      (Finset.mem_filter.mp hj).1 ne).mono (open' i) (open' j))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (h.trans (measure_mono ?_))
  · have ratio : m * (t / W) ^ (1 - beta) ≤ η ^ (1 - beta) := by
      have t1 : t / W ≤ 1 := (div_le_one pW).mpr tW
      rcases le_total (t / W) (eta₁ / 2) with e | e
      · rw [show η = t / W from min_eq_left e]
        exact mul_le_of_le_one_left (by positivity) m1
      · rw [show η = eta₁ / 2 from min_eq_right e]
        exact mul_le_of_le_one_right pm.le (Real.rpow_le_one (by positivity) t1 pg.le)
    have := mul_le_mul_of_nonneg_left ratio (show 0 ≤ c₁ * W ^ 2 by positivity)
    refine le_trans (le_of_eq ?_) this
    field_simp
  · rintro z ⟨⟨h1, h2⟩, free⟩
    refine ⟨⟨⟨h1.1.le, ?_⟩, ⟨h2.1.le, ?_⟩⟩, ?_⟩
    · have := h1.2
      rw [zero_add] at this
      exact this.le
    · have := h2.2
      rw [zero_add] at this
      exact this.le
    · simpa only [same] using free

end CandidateI.Printed
