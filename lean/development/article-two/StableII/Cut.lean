import AppendixA.Cut.Statement

/-!
# Lemma A.4 of Article II-R10 (`mult:cut`): cutting with a prescribed order

`StableII.cutHT` is the lemma with the loss `HT` printed in the stable paper:
for an arc `γ`, an irreducible `X ⊆ 𝔸ⁿ` of degree `H` (also the ambient space,
`X = ⊥`, where `μ = +∞`), `Q ∉ I(X)` of degree at most `T` and
`μ(X), ν(Q) ≥ w > 0`, some component `X'` of `X ∩ {Q = 0}` has
`dim X' = dim X − 1`, `deg X' ≤ HT` and `μ(X') ≥ w/(HT)` (stated without
division, as `w ≤ HT · μ(X')`).

The theorem `cutHT` below is a verbatim copy of the reviewed file
`papers/reviews/2026-12-30-stable/CutHT.lean` (SHA-256
`a8961544b99f614ed08e5f0e80d3207c17850ebc3f19e5f00eb8f2797a06f167`, commit
`f5e36566`); `lean/tools/check_cut_source.py` fails if the two diverge. It
derives the loss `HT` from the projection core `A192.cut_core` and the
dimension and degree bounds `A192.section_dim_deg` of the historical
development. The historical `A192.cutStatement` gives only the weaker loss
`nHT` (`n` the number of variables); it is kept as historical evidence.

`cutHTReal` adds the step for a finite positive *real* `w`: orders are
integers or `+∞`, so `w ≤ μ` is equivalent to `⌈w⌉ ≤ μ`, and `cutHT` applied to
`⌈w⌉` gives the printed conclusion `w ≤ HT · μ(X')` in `ℝ≥0∞`.
-/

noncomputable section
namespace StableII
open MvPolynomial A152 A158 A186 A192 PowerSeries
universe u v
variable {C : Type u} [Field C] [IsAlgClosed C] {σ : Type v} [Fintype σ]

theorem cutHT (arc : σ → PowerSeries C) (X : Ideal (MvPolynomial σ C))
    (Q : MvPolynomial σ C) (H T w : ℕ) (hX : X.IsPrime) (hH : deg X = H) (hQ : Q ∉ X)
    (hT : Q.totalDegree ≤ T) (hw : 0 < w) (hμ : (w : ℕ∞) ≤ mu arc X)
    (hν : (w : ℕ∞) ≤ nu arc Q) :
    ∃ X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes,
      dim X' + 1 = dim X ∧ deg X' ≤ H * T ∧
      (w : ℕ∞) ≤ ((H * T : ℕ) : ℕ∞) * mu arc X' := by
  obtain ⟨A⟩ := exists_arcVal C
  obtain ⟨X', hX', hcontact⟩ := cut_core A arc X Q H T w hX hH hQ hT hw hμ hν
  obtain ⟨hdim, hdeg⟩ := section_dim_deg hX hQ hT hX'
  exact ⟨X', hX', hdim, by rw [mul_comm, ← hH]; exact hdeg, hcontact⟩

open scoped ENNReal in
/-- An order in `ℕ∞` that dominates a positive real `w` dominates `⌈w⌉`. -/
theorem ceil_le_of_ofReal_le {w : ℝ} {n : ℕ∞} (h : ENNReal.ofReal w ≤ (n : ℝ≥0∞)) :
    ((⌈w⌉₊ : ℕ) : ℕ∞) ≤ n := by
  induction n using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    have h' : ENNReal.ofReal w ≤ ENNReal.ofReal (m : ℝ) := by
      simpa [ENNReal.ofReal_natCast] using h
    have hw : w ≤ m := by
      rcases le_or_gt w 0 with hw | hw
      · exact hw.trans (Nat.cast_nonneg m)
      · exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg m)).1 h'
    exact_mod_cast Nat.ceil_le.2 hw

open scoped ENNReal in
/-- Lemma A.4 for a finite positive real `w`, as printed: `μ(X') ≥ w/(HT)`,
written `w ≤ HT · μ(X')` in `ℝ≥0∞`. -/
theorem cutHTReal (arc : σ → PowerSeries C) (X : Ideal (MvPolynomial σ C))
    (Q : MvPolynomial σ C) (H T : ℕ) (w : ℝ) (hX : X.IsPrime) (hH : deg X = H) (hQ : Q ∉ X)
    (hT : Q.totalDegree ≤ T) (hw : 0 < w) (hμ : ENNReal.ofReal w ≤ (mu arc X : ℝ≥0∞))
    (hν : ENNReal.ofReal w ≤ (nu arc Q : ℝ≥0∞)) :
    ∃ X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes,
      dim X' + 1 = dim X ∧ deg X' ≤ H * T ∧
      ENNReal.ofReal w ≤ ((H * T : ℕ) : ℝ≥0∞) * (mu arc X' : ℝ≥0∞) := by
  obtain ⟨X', hX', hdim, hdeg, hc⟩ := cutHT arc X Q H T ⌈w⌉₊ hX hH hQ hT
    (Nat.ceil_pos.2 hw) (ceil_le_of_ofReal_le hμ) (ceil_le_of_ofReal_le hν)
  refine ⟨X', hX', hdim, hdeg, ?_⟩
  have up : ENNReal.ofReal w ≤ ((⌈w⌉₊ : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil w)
  have cast := ENat.toENNReal_le.2 hc
  rw [ENat.toENNReal_mul] at cast
  simp only [ENat.toENNReal_coe] at cast
  exact up.trans cast

end StableII
