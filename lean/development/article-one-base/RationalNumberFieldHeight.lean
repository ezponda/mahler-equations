import RationalFinitePlaces
import Mathlib.NumberTheory.Height.NumberField

/-! Agreement of the projective height in the local reciprocal proof
with the number-field height used by the effective theorem. -/
namespace ArticleI.Manuscript
open Finset NumberField

theorem integerGcdOfPrimitive {I : Type} [Fintype I] (x : I → ℤ)
    (h : ∀ k : ℕ, (∀ i, k ∣ (x i).natAbs) → k = 1) :
    univ.gcd x = 1 := by
  let g := univ.gcd x
  have gabs : g.natAbs = 1 := h _ (fun i =>
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (mem_univ i)))
  have gnorm : normalize g = g := Finset.normalize_gcd
  change g = 1
  rw [← gnorm, ← Int.abs_eq_normalize, ← Int.natCast_natAbs, gabs, Nat.cast_one]

theorem naturalSup_eq_absSup {I : Type} [Fintype I] [Nonempty I] (x : I → ℤ) :
    (minimalTupleHeight x : ℤ) = ⨆ i, |x i| := by
  unfold minimalTupleHeight
  rw [sup_univ_eq_ciSup]
  have mono : Monotone (fun n : ℕ => (n : ℤ)) := by
    intro a b h
    change (a : ℤ) ≤ b
    exact_mod_cast h
  exact (Finite.map_iSup_of_monotone _ mono).trans
    (by simp only [Int.natCast_natAbs])

theorem rationalProjectiveHeight_log_eq {I : Type} [Fintype I] [Nonempty I]
    (x : I → ℚ) (hx : x ≠ 0) : Height.logHeight x = Real.log (rationalProjectiveHeight x : ℝ) := by
  obtain ⟨z, rep⟩ := existsPrimitiveRepresentative hx
  have height := rationalProjectiveHeight_eq rep
  obtain ⟨_, primitive, c, cn, eq⟩ := rep
  have repEq : x = c • (((↑) : ℤ → ℚ) ∘ z) := funext eq
  conv_lhs => rw [repEq]
  rw [Height.logHeight_smul_eq_logHeight _ cn, Rat.logHeight_eq_max_abs_of_gcd_eq_one
    (integerGcdOfPrimitive z primitive), ← naturalSup_eq_absSup z, height, Int.cast_natCast]

theorem rationalInfinitePlaceMultiplicity (w : InfinitePlace ℚ) : w.mult = 1 := by
  have eq : w = Rat.infinitePlace := Subsingleton.elim _ _
  rw [eq, InfinitePlace.mult, if_pos Rat.isReal_infinitePlace]

end ArticleI.Manuscript
