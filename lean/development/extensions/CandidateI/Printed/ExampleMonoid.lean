import CandidateI.Printed.TwistExample

/-!
# Remark 8.8 (`twobases`): the indecomposable elements of the monoid

Article I, Section 8 (`local.tex`, lines 377 to 380): the exponent vectors `(2,0,1)`, `(1,1,1)`, `(0,2,1)` "span a
plane, since `30² = 20·45`, and they are the three indecomposable elements of the monoid of lattice points
of that plane in `ℕ³`". The monoid is `{e | toInt e ∈ planeLattice (ray p r) (ray q r)}`: the exponents, with
entries in `ℕ`, that lie in the plane. Here `p, q, r` are distinct variables of any alphabet; the other
coordinates of the points of the plane vanish.
-/

set_option autoImplicit false

open scoped Classical

noncomputable section
namespace CandidateI.Printed.Twists

variable {σ : Type} {p q r : σ}

theorem ray_other {a b i : σ} (ha : i ≠ a) (hb : i ≠ b) : ray a b i = 0 := by
  simp [ray, ha.symm, hb.symm]

/-- The points of the plane: `e_p + e_q = 2 e_r`, and the other coordinates are zero. -/
theorem plane_iff (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (e : σ →₀ ℕ) :
    toInt e ∈ planeLattice (ray p r) (ray q r) ↔
      e p + e q = 2 * e r ∧ ∀ i, i ≠ p → i ≠ q → i ≠ r → e i = 0 := by
  obtain ⟨a, b, c, d, g, f, -⟩ := ray_values hpq hpr hqr
  constructor
  · rintro ⟨x, y, h⟩
    have h (i : σ) : (e i : ℚ) = x * ray p r i + y * ray q r i := by
      have := h i
      change ((e i : ℤ) : ℚ) = _ at this
      rwa [Int.cast_natCast] at this
    have hp := h p
    have hq := h q
    have hr := h r
    rw [a, d] at hp
    rw [b, g] at hq
    rw [c, f] at hr
    push_cast at hp hq hr
    refine ⟨?_, fun i i1 i2 i3 => ?_⟩
    · have : (e p : ℚ) + e q = 2 * e r := by linarith
      exact_mod_cast this
    · have := h i
      rw [ray_other i1 i3, ray_other i2 i3] at this
      push_cast at this
      have z : (e i : ℚ) = 0 := by linarith
      exact_mod_cast z
  · rintro ⟨sum, zero⟩
    have sum' : (e p : ℚ) + e q = 2 * e r := by exact_mod_cast sum
    refine ⟨e p / 2, e q / 2, fun i => ?_⟩
    change ((e i : ℤ) : ℚ) = _
    rw [Int.cast_natCast]
    by_cases i1 : i = p
    · rw [i1, a, d]
      push_cast
      ring
    by_cases i2 : i = q
    · rw [i2, b, g]
      push_cast
      ring
    by_cases i3 : i = r
    · rw [i3, c, f]
      push_cast
      linarith
    rw [zero i i1 i2 i3, ray_other i1 i3, ray_other i2 i3]
    simp

theorem zero_of_third (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {e : σ →₀ ℕ}
    (h : toInt e ∈ planeLattice (ray p r) (ray q r)) (hr : e r = 0) : e = 0 := by
  obtain ⟨sum, zero⟩ := (plane_iff hpq hpr hqr e).mp h
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.zero_apply]
  by_cases i1 : i = p
  · rw [i1]
    omega
  by_cases i2 : i = q
  · rw [i2]
    omega
  by_cases i3 : i = r
  · rw [i3, hr]
  exact zero i i1 i2 i3

/-- **Remark 8.8 (`twobases`)**: `(2,0,1)`, `(1,1,1)` and `(0,2,1)` are exactly the indecomposable elements of the
monoid of points with entries in `ℕ` of the plane that they span: the nonzero elements that are not a sum
of two nonzero elements of the monoid. Uses: none. -/
theorem indecomposable_iff (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (e : σ →₀ ℕ) :
    (toInt e ∈ planeLattice (ray p r) (ray q r) ∧ e ≠ 0 ∧
        ∀ u v : σ →₀ ℕ, toInt u ∈ planeLattice (ray p r) (ray q r) →
          toInt v ∈ planeLattice (ray p r) (ray q r) → u + v = e → u = 0 ∨ v = 0) ↔
      e = ray p r ∨ e = middle p q r ∨ e = ray q r := by
  obtain ⟨a, b, c, d, g, f, m⟩ := ray_values hpq hpr hqr
  have m' : middle p q r q = 1 := by simp [middle, hpq, hqr.symm]
  have m'' : middle p q r r = 1 := by simp [middle, hpr, hqr]
  have other (i : σ) (i1 : i ≠ p) (i2 : i ≠ q) (i3 : i ≠ r) : middle p q r i = 0 := by
    simp [middle, i1.symm, i2.symm, i3.symm]
  have h1 := (plane_iff hpq hpr hqr (ray p r)).mpr
    ⟨by rw [a, b, c], fun i i1 _ i3 => ray_other i1 i3⟩
  have h2 := (plane_iff hpq hpr hqr (middle p q r)).mpr ⟨by rw [m, m', m''], other⟩
  have h3 := (plane_iff hpq hpr hqr (ray q r)).mpr
    ⟨by rw [d, g, f], fun i _ i2 i3 => ray_other i2 i3⟩
  constructor
  · rintro ⟨he, ne, indec⟩
    obtain ⟨sum, zero⟩ := (plane_iff hpq hpr hqr e).mp he
    have pos : e r ≠ 0 := fun h => ne (zero_of_third hpq hpr hqr he h)
    have peel (w : σ →₀ ℕ) (hw : toInt w ∈ planeLattice (ray p r) (ray q r)) (one : w r = 1)
        (lp : w p ≤ e p) (lq : w q ≤ e q) : e = w := by
      obtain ⟨sum', zero'⟩ := (plane_iff hpq hpr hqr w).mp hw
      have le : w ≤ e := by
        intro i
        by_cases i1 : i = p
        · rw [i1]
          exact lp
        by_cases i2 : i = q
        · rw [i2]
          exact lq
        by_cases i3 : i = r
        · rw [i3]
          omega
        rw [zero' i i1 i2 i3]
        exact Nat.zero_le _
      have rest : toInt (e - w) ∈ planeLattice (ray p r) (ray q r) := by
        refine (plane_iff hpq hpr hqr _).mpr ⟨?_, fun i i1 i2 i3 => ?_⟩
        · simp only [Finsupp.tsub_apply]
          omega
        · rw [Finsupp.tsub_apply, zero i i1 i2 i3, Nat.zero_sub]
      rcases indec w (e - w) hw rest (add_tsub_cancel_of_le le) with h | h
      · rw [h, Finsupp.zero_apply] at one
        exact absurd one zero_ne_one
      · rw [← add_tsub_cancel_of_le le, h, add_zero]
    by_cases ep : e p = 0
    · exact Or.inr (Or.inr (peel _ h3 f (by omega) (by omega)))
    by_cases eq : e q = 0
    · exact Or.inl (peel _ h1 c (by omega) (by omega))
    exact Or.inr (Or.inl (peel _ h2 m'' (by omega) (by omega)))
  · intro h
    have main (he : toInt e ∈ planeLattice (ray p r) (ray q r)) (one : e r = 1) :
        toInt e ∈ planeLattice (ray p r) (ray q r) ∧ e ≠ 0 ∧
          ∀ u v : σ →₀ ℕ, toInt u ∈ planeLattice (ray p r) (ray q r) →
            toInt v ∈ planeLattice (ray p r) (ray q r) → u + v = e → u = 0 ∨ v = 0 := by
      refine ⟨he, fun z => ?_, fun u v hu hv s => ?_⟩
      · rw [z, Finsupp.zero_apply] at one
        exact zero_ne_one one
      · have sr := DFunLike.congr_fun s r
        rw [Finsupp.add_apply, one] at sr
        by_cases ur : u r = 0
        · exact Or.inl (zero_of_third hpq hpr hqr hu ur)
        · exact Or.inr (zero_of_third hpq hpr hqr hv (by omega))
    rcases h with rfl | rfl | rfl
    · exact main h1 c
    · exact main h2 m''
    · exact main h3 f

end CandidateI.Printed.Twists
