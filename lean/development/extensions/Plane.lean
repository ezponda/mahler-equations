import Mathlib

/-!
# Rational segments in a normalized plane

A finite nonempty family in the level set of a linear form at one,
with span of dimension at most two, lies in a rational segment whose
endpoints belong to the family. The ambient space may be infinite-dimensional.
-/

set_option autoImplicit false

namespace BetaI.Plane

open Submodule

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Two distinct normalized vectors already span the whole family. -/
private theorem span_pair_eq (s : Finset V) (l : V →ₗ[ℚ] ℚ)
    (hn : ∀ v ∈ s, l v = 1)
    (hd : Module.finrank ℚ (span ℚ (s : Set V)) ≤ 2)
    {x y : V} (hx : x ∈ s) (hy : y ∈ s) (hne : y ≠ x) :
    span ℚ ({x, y} : Set V) = span ℚ (s : Set V) := by
  have hi : LinearIndependent ℚ ![x, y] := by
    apply linearIndependent_fin2.mpr
    change y ≠ 0 ∧ ∀ c : ℚ, c • y ≠ x
    constructor
    · intro h
      have h1 := hn y hy
      simp [h] at h1
    · intro c hc
      have hc1 : c = 1 := by
        simpa [map_smul, hn y hy, hn x hx] using congrArg l hc
      exact hne (by simpa [hc1] using hc)
  have hdim : Module.finrank ℚ (span ℚ ({x, y} : Set V)) = 2 := by
    have eq : Set.range ![x, y] = ({x, y} : Set V) := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
    rw [← eq, finrank_span_eq_card hi, Fintype.card_fin]
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_mono
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hx
    · have hzy : z = y := Set.mem_singleton_iff.mp hz
      exact hzy.symm ▸ hy
  · exact hd.trans hdim.ge

/-- Interpolate along a rational line, including coincident endpoints. -/
private theorem interpolate (x d : V) {p q t : ℚ} (hp : p ≤ t) (hq : t ≤ q) :
    x + t • d ∈ segment ℚ (x + p • d) (x + q • d) := by
  rcases (hp.trans hq).eq_or_lt with he | hlt
  · have ht : t = p := le_antisymm (hq.trans he.ge) hp
    exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simp [ht]⟩
  have hpos : 0 < q - p := sub_pos.mpr hlt
  let c : ℚ := (t - p) / (q - p)
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hp) hpos.le
  have hc1 : c ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have hct : c * (q - p) = t - p := div_mul_cancel₀ _ hpos.ne'
  have ht : (1 - c) * p + c * q = t := by linarith
  refine ⟨1 - c, c, sub_nonneg.mpr hc1, hc, sub_add_cancel 1 c, ?_⟩
  calc
    _ = x + ((1 - c) * p + c * q) • d := by module
    _ = x + t • d := by rw [ht]

/-- A nonempty finite normalized set of rank at most two is contained in
a rational segment with endpoints in the set. They may coincide. -/
theorem exists_segment (s : Finset V) (hs : s.Nonempty) (l : V →ₗ[ℚ] ℚ)
    (hn : ∀ v ∈ s, l v = 1)
    (hd : Module.finrank ℚ (span ℚ (s : Set V)) ≤ 2) :
    ∃ a ∈ s, ∃ b ∈ s, ∀ v ∈ s, v ∈ segment ℚ a b := by
  classical
  obtain ⟨x, hx⟩ := hs
  by_cases h : ∃ y ∈ s, y ≠ x
  · obtain ⟨y, hy, hne⟩ := h
    have hspan := span_pair_eq s l hn hd hx hy hne
    have coords : ∀ v : V, ∃ t : ℚ, v ∈ s → v = x + t • (y - x) := by
      intro v
      by_cases hv : v ∈ s
      · have hm : v ∈ span ℚ ({x, y} : Set V) := by
          rw [hspan]
          exact subset_span (show v ∈ (s : Set V) from hv)
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hm
        have hsum : a + b = 1 := by
          simpa [map_smul, hn x hx, hn y hy, hn v hv] using congrArg l hab
        refine ⟨b, fun _ => ?_⟩
        calc
          v = a • x + b • y := hab.symm
          _ = x + b • (y - x) := by
            rw [show a = 1 - b by linarith]
            module
      · exact ⟨0, fun hv' => (hv hv').elim⟩
    choose t ht using coords
    obtain ⟨a, ha, hmin⟩ := s.exists_min_image t ⟨x, hx⟩
    obtain ⟨b, hb, hmax⟩ := s.exists_max_image t ⟨x, hx⟩
    refine ⟨a, ha, b, hb, ?_⟩
    intro v hv
    have hm := interpolate x (y - x) (hmin v hv) (hmax v hv)
    rw [← ht v hv, ← ht a ha, ← ht b hb] at hm
    exact hm
  · refine ⟨x, hx, x, hx, ?_⟩
    intro v hv
    have he : v = x := by
      by_contra hne
      exact h ⟨v, hv, hne⟩
    exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simp [he]⟩

end BetaI.Plane
