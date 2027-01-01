import BandGroups
import Mathlib.RingTheory.Derivation.Basic

/-! The minimal-term differential argument for the nonbinomial quotient. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- A family with logarithmic derivatives in a subfield has no nontrivial
relation over that subfield if all pairwise ratios lie outside it and
the chosen derivations detect every element outside it. -/
theorem differentialSeparation {F I R : Type} [Field F] [CommRing R] [Algebra R F]
    (E : Subfield F) (derivs : Set (Derivation R F F))
    (stable : ∀ D ∈ derivs, ∀ y ∈ E, D y ∈ E)
    (detect : ∀ y ∉ E, ∃ D ∈ derivs, D y ≠ 0)
    (x : I → F) (units : ∀ i, x i ≠ 0)
    (ratios : ∀ i j, i ≠ j → x i / x j ∉ E)
    (logarithmic : ∀ D ∈ derivs, ∀ i j,
      D (x i / x j) / (x i / x j) ∈ E)
    (t : Finset I) (occupied : t.Nonempty) (c : I → F)
    (coeffs : ∀ i ∈ t, c i ∈ E ∧ c i ≠ 0) :
    (∑ i ∈ t, c i * x i) ≠ 0 := by
  classical
  induction t using Finset.strongInductionOn generalizing c with
  | _ t ih =>
    intro h
    obtain ⟨i,hi⟩ := occupied
    by_cases single : t = {i}
    · simp [single,(coeffs i hi).2,units i] at h
    have find : ∃ j ∈ t, j ≠ i := by
      by_contra no
      push Not at no
      apply single
      ext k
      exact ⟨fun hk => mem_singleton.mpr (no k hk),
        fun hk => (mem_singleton.mp hk).symm ▸ hi⟩
    obtain ⟨j,hj,ne⟩ := find
    let a (k : I) := c k / c i
    let u (k : I) := x k / x i
    have an (k : I) (hk : k ∈ t) : a k ≠ 0 := div_ne_zero (coeffs k hk).2 (coeffs i hi).2
    have ae (k : I) (hk : k ∈ t) : a k ∈ E := E.div_mem (coeffs k hk).1 (coeffs i hi).1
    have un (k : I) : u k ≠ 0 := div_ne_zero (units k) (units i)
    have outside : a j * u j ∉ E := by
      intro inside
      apply ratios j i ne
      have := E.div_mem inside (ae j hj)
      simpa [mul_comm (a j),mul_div_cancel_right₀ _ (an j hj)] using this
    obtain ⟨D,hD,nonzero⟩ := detect _ outside
    let b (k : I) := D (a k) + a k * (D (u k) / u k)
    have bE (k : I) (hk : k ∈ t) : b k ∈ E :=
      E.add_mem (stable D hD _ (ae k hk)) (E.mul_mem (ae k hk) (logarithmic D hD k i))
    have derivative (k : I) : D (a k * u k) = b k * u k := by
      rw [D.leibniz,smul_eq_mul,smul_eq_mul]
      dsimp [b]
      rw [add_mul,mul_assoc,mul_comm (u k),div_mul_cancel₀ _ (un k),add_comm]
    have bj : b j ≠ 0 := by
      intro z
      exact nonzero (by rw [derivative,z,zero_mul])
    have bi : b i = 0 := by
      simp [b,a,u,(coeffs i hi).2,units i]
    have scale (k : I) : a k * u k = (c k*x k)/(c i*x i) := by
      simp only [a,u,div_mul_div_comm]
    have normalized : ∑ k ∈ t, a k * u k = 0 := by
      simp_rw [scale]
      rw [← sum_div,h,zero_div]
    have dh := congrArg D normalized
    simp only [map_sum,map_zero,derivative] at dh
    have relation : ∑ k ∈ t, b k * x k = 0 := by
      simp_rw [u, ← mul_div_assoc, ← sum_div] at dh
      exact (div_eq_zero_iff.mp dh).resolve_right (units i)
    let s := t.filter (fun k => b k ≠ 0)
    have sub : s ⊂ t := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨filter_subset _ _,?_⟩
      intro same
      have hh : i ∈ s := by rw [same]; exact hi
      exact (mem_filter.mp (show i ∈ t.filter (fun k => b k ≠ 0) from hh)).2 bi
    have srelation : ∑ k ∈ s, b k*x k = 0 := by
      rw [← relation]
      apply sum_subset (filter_subset _ _)
      intro k hk outside
      have z : b k = 0 := by simpa [s,hk] using outside
      simp [z]
    exact ih s sub ⟨j,mem_filter.mpr ⟨hj,bj⟩⟩ b
      (fun k hk => ⟨bE k (mem_filter.mp hk).1,(mem_filter.mp hk).2⟩) srelation

end ArticleI.Manuscript
