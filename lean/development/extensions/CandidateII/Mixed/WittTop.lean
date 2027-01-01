import Core.Group169
import Core.Spread151
import Mathlib.RingTheory.WittVector.InitTail
import Mathlib.RingTheory.WittVector.Domain

/-!
# Triangularity of Witt coordinates

Auxiliary facts for the positive Witt levels of Lemmas 5.9-5.11 of Article II.
For a subring `A` of `R` and `n : ℕ`, `LowIn A n x` says that the coordinates of `x ∈ W(R)` below
`n` lie in `A`. Sums and products preserve it, and modulo `A` the coordinate `n` is additive
(`add_top`) and multiplication by a vector over `A` multiplies it by a `p^n`-th power (`mul_top`).
`triangular_onto` solves a triangular system with an arbitrary index set and a rank in `ℕ`.
`dense_change` is `II151.denseChange` for an arbitrary index set.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open WittVector

section Low
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [CommRing R] (A : Subring R) (n : ℕ)

/-- The coordinates below `n` lie in `A`. -/
def LowIn (x : WittVector p R) : Prop := ∀ i < n, x.coeff i ∈ A

variable {A n} {x y : WittVector p R}

omit hp in
theorem coeff_init_lt (x : WittVector p R) {i : ℕ} (h : i < n) :
    (init n x).coeff i = x.coeff i := by
  simp [init, select, coeff_mk, h]

omit hp in
theorem coeff_init_ge (x : WittVector p R) {i : ℕ} (h : ¬ i < n) : (init n x).coeff i = 0 := by
  simp [init, select, coeff_mk, h]

omit hp in
theorem coeff_tail_lt (x : WittVector p R) {i : ℕ} (h : i < n) : (tail n x).coeff i = 0 := by
  simp [tail, select, coeff_mk, h]

omit hp in
theorem coeff_tail_ge (x : WittVector p R) {i : ℕ} (h : n ≤ i) :
    (tail n x).coeff i = x.coeff i := by
  simp [tail, select, coeff_mk, h]

theorem init_from (hx : LowIn A n x) :
    ∃ y : WittVector p A, WittVector.map A.subtype y = init n x := by
  classical
  refine ⟨WittVector.mk p fun i => if h : i < n then ⟨x.coeff i, hx i h⟩ else 0, ?_⟩
  ext i
  rw [map_coeff, coeff_mk]
  by_cases h : i < n
  · rw [dite_eq_left h, coeff_init_lt x h]
    rfl
  · rw [dite_eq_right h, coeff_init_ge x h, map_zero]

theorem all_from (hx : ∀ i, x.coeff i ∈ A) : ∃ y : WittVector p A, WittVector.map A.subtype y = x := by
  refine ⟨WittVector.mk p fun i => ⟨x.coeff i, hx i⟩, ?_⟩
  ext i
  rw [map_coeff, coeff_mk]
  rfl

theorem coeff_mem_of_map (y : WittVector p A) (i : ℕ) :
    (WittVector.map A.subtype y).coeff i ∈ A := by
  rw [map_coeff]
  exact (y.coeff i).2

theorem LowIn.add (hx : LowIn A n x) (hy : LowIn A n y) : LowIn A n (x + y) := by
  obtain ⟨a, ha⟩ := init_from hx
  obtain ⟨b, hb⟩ := init_from hy
  intro i hi
  rw [← coeff_init_lt (x + y) hi, init_add, coeff_init_lt _ hi, ← ha, ← hb, ← map_add]
  exact coeff_mem_of_map _ i

theorem LowIn.mul (hx : LowIn A n x) (hy : LowIn A n y) : LowIn A n (x * y) := by
  obtain ⟨a, ha⟩ := init_from hx
  obtain ⟨b, hb⟩ := init_from hy
  intro i hi
  rw [← coeff_init_lt (x * y) hi, init_mul, coeff_init_lt _ hi, ← ha, ← hb, ← map_mul]
  exact coeff_mem_of_map _ i

theorem lowIn_natCast (k : ℕ) (i : ℕ) : ((k : WittVector p R)).coeff i ∈ A := by
  rw [← map_natCast (WittVector.map A.subtype) k]
  exact coeff_mem_of_map _ i

theorem lowIn_zero : LowIn A n (0 : WittVector p R) := by
  intro i _
  rw [zero_coeff]
  exact A.zero_mem

theorem LowIn.sum {I : Type} (s : Finset I) (f : I → WittVector p R) (h : ∀ i ∈ s, LowIn A n (f i)) :
    LowIn A n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (LowIn A n) (fun _ _ => LowIn.add) lowIn_zero h

omit A hp in
theorem LowIn.of_forall {A : Subring R} (h : ∀ i, x.coeff i ∈ A) : LowIn A n x := fun i _ => h i

/-- Two vectors vanishing below `n`. -/
theorem add_of_low_zero (hx : ∀ i < n, x.coeff i = 0) (hy : ∀ i < n, y.coeff i = 0) :
    (∀ i < n, (x + y).coeff i = 0) ∧ (x + y).coeff n = x.coeff n + y.coeff n := by
  have e : x + y = verschiebung^[n] (x.shift n + y.shift n) := by
    conv_lhs => rw [eq_iterate_verschiebung hx, eq_iterate_verschiebung hy]
    exact (iterate_map_add verschiebung n _ _).symm
  refine ⟨fun i hi => by rw [e, iterate_verschiebung_coeff_eq_zero _ hi], ?_⟩
  have h := iterate_verschiebung_coeff (x.shift n + y.shift n) n 0
  rw [zero_add] at h
  rw [e, h, add_coeff_zero, shift_coeff, shift_coeff, add_zero]

theorem neg_of_low_zero (hx : ∀ i < n, x.coeff i = 0) :
    (∀ i < n, (-x).coeff i = 0) ∧ (-x).coeff n = -x.coeff n := by
  have e : -x = verschiebung^[n] (-x.shift n) := by
    conv_lhs => rw [eq_iterate_verschiebung hx]
    exact (iterate_map_neg (verschiebung (p := p) (R := R)) n (x.shift n)).symm
  refine ⟨fun i hi => by rw [e, iterate_verschiebung_coeff_eq_zero _ hi], ?_⟩
  have h := iterate_verschiebung_coeff (-x.shift n) n 0
  rw [zero_add] at h
  have h0 : (-x.shift n).coeff 0 = -(x.shift n).coeff 0 := map_neg (constantCoeff (p := p)) _
  rw [e, h, h0, shift_coeff, add_zero]

/-- Adding a vector that vanishes below `n` changes the coordinates up to `n` additively. -/
theorem add_pure (z : WittVector p R) (hy : ∀ i < n, y.coeff i = 0) :
    (∀ i < n, (z + y).coeff i = z.coeff i) ∧ (z + y).coeff n = z.coeff n + y.coeff n := by
  obtain ⟨h1, h2⟩ := add_of_low_zero (fun i hi => coeff_tail_lt z hi) hy
  have e : z + y = init n z + (tail n z + y) := by rw [← add_assoc, init_add_tail]
  have d : ∀ i, (init n z).coeff i = 0 ∨ (tail n z + y).coeff i = 0 := by
    intro i
    by_cases h : i < n
    · exact Or.inr (h1 i h)
    · exact Or.inl (coeff_init_ge z h)
  constructor
  · intro i hi
    rw [e, coeff_add_of_disjoint _ _ _ d, h1 i hi, add_zero, coeff_init_lt z hi]
  · rw [e, coeff_add_of_disjoint _ _ _ d, h2, coeff_init_ge z (lt_irrefl n), zero_add,
      coeff_tail_ge z le_rfl]

/-- Coordinate `n` of a sum, modulo the lower coordinates. -/
theorem add_top (hx : LowIn A n x) (hy : LowIn A n y) :
    (x + y).coeff n - x.coeff n - y.coeff n ∈ A := by
  obtain ⟨a, ha⟩ := init_from hx
  obtain ⟨b, hb⟩ := init_from hy
  obtain ⟨h1, h2⟩ := add_of_low_zero (fun i hi => coeff_tail_lt x hi)
    (fun i hi => coeff_tail_lt y hi)
  have e : x + y = (init n x + init n y) + (tail n x + tail n y) := by
    rw [add_add_add_comm, init_add_tail, init_add_tail]
  rw [e, (add_pure _ h1).2, h2, coeff_tail_ge x le_rfl, coeff_tail_ge y le_rfl,
    ← ha, ← hb, ← map_add]
  have : ∀ u v t : R, u + (v + t) - v - t = u := fun u v t => by ring
  rw [this]
  exact coeff_mem_of_map _ n

/-- Coordinate `n` of a product with a vector over `A`, modulo the lower coordinates. -/
theorem mul_top [CharP R p] {c : WittVector p R} (hc : ∀ i, c.coeff i ∈ A) (hx : LowIn A n x) :
    (c * x).coeff n - c.coeff 0 ^ p ^ n * x.coeff n ∈ A := by
  obtain ⟨a, ha⟩ := init_from hx
  obtain ⟨c', hc'⟩ := all_from hc
  have e : c * x = c * init n x + verschiebung^[n] ((tail n x).shift n * frobenius^[n] c) := by
    rw [← iterate_verschiebung_mul_left,
      ← eq_iterate_verschiebung (fun i hi => coeff_tail_lt x hi), mul_comm (tail n x), ← mul_add,
      init_add_tail]
  have h := iterate_verschiebung_coeff ((tail n x).shift n * frobenius^[n] c) n 0
  rw [zero_add] at h
  rw [e, (add_pure _ fun i hi => iterate_verschiebung_coeff_eq_zero _ hi).2, h, mul_coeff_zero,
    shift_coeff, add_zero, coeff_tail_ge x le_rfl, iterate_frobenius_coeff, ← ha, ← hc', ← map_mul]
  have : ∀ u v t : R, u + v * t - t * v = u := fun u v t => by ring
  rw [this]
  exact coeff_mem_of_map _ n

end Low

/-- A triangular system with an arbitrary index set can be solved, with prescribed coordinates
below `cut` that satisfy their own equations. -/
theorem triangular_onto {I X : Type} [Inhabited X] (r : I → ℕ) (F : (I → X) → I → X)
    (dep : ∀ i x y, x i = y i → (∀ j, r j < r i → x j = y j) → F x i = F y i)
    (cut : ℕ) (x y : I → X)
    (ok : ∀ i, r i < cut → F x i = y i)
    (solve : ∀ i, cut ≤ r i → ∀ x : I → X, ∃ a, ∀ z : I → X, z i = a → (∀ j, r j < r i → z j = x j) → F z i = y i) :
    ∃ z, (∀ i, r i < cut → z i = x i) ∧ F z = y := by
  classical
  let wf := (measure r).wf
  let step : ∀ i, (∀ j, r j < r i → X) → X := fun i prev =>
    if h : r i < cut then x i
    else Classical.choose (solve i (not_lt.mp h) (fun j => if h : r j < r i then prev j h else default))
  let z : I → X := wf.fix step
  have hz : ∀ i, z i = step i (fun j _ => z j) := fun i => wf.fix_eq step i
  have low : ∀ i, r i < cut → z i = x i := by
    intro i hi
    rw [hz]
    exact dite_eq_left hi
  refine ⟨z, low, funext fun i => ?_⟩
  by_cases h : r i < cut
  · rw [← ok i h]
    exact dep i z x (low i h) (fun j hj => low j (hj.trans h))
  · have hs := Classical.choose_spec
      (solve i (not_lt.mp h) (fun j => if h : r j < r i then z j else default))
    refine hs z ?_ fun j hj => by simp only [dite_eq_left hj]
    rw [hz]
    exact dite_eq_right h

/-- `II151.denseChange` for an arbitrary index set. -/
theorem dense_change {I Ω E : Type} [Field Ω] [Field E] (f : Ω →+* E) {S : Set (I → Ω)}
    (h : ∀ P : MvPolynomial I Ω, (∀ a ∈ S, MvPolynomial.eval a P = 0) → P = 0)
    (P : MvPolynomial I E) (z : ∀ a ∈ S, MvPolynomial.eval (f ∘ a) P = 0) : P = 0 := by
  classical
  let : Algebra Ω E := f.toAlgebra
  ext i
  suffices H : P.coeff i = 0 by simpa using H
  by_contra hi
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero Ω hi
  let Q : MvPolynomial I Ω := ∑ d ∈ P.support, MvPolynomial.monomial d (g (P.coeff d))
  have vanish (a : I → Ω) : MvPolynomial.eval a Q = g (MvPolynomial.eval (f ∘ a) P) := by
    conv_rhs => rw [P.as_sum]
    unfold Q
    rw [map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro d _
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    let r := d.prod fun j m => a j ^ m
    have e : (d.prod fun j m => (f ∘ a) j ^ m) = f r := by
      simp only [r, Finsupp.prod, map_prod, map_pow, Function.comp_apply]
    rw [e, mul_comm (P.coeff d),
      show f r * P.coeff d = r • P.coeff d from (Algebra.smul_def _ _).symm, map_smul, smul_eq_mul,
      mul_comm]
  have zero := h Q (fun a ha => by rw [vanish, z a ha, map_zero])
  have qi : Q.coeff i = g (P.coeff i) := by
    unfold Q
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
    · simp
    · intro d _ dn
      simp [MvPolynomial.coeff_monomial, dn]
    · exact fun hn => False.elim (hn (MvPolynomial.mem_support_iff.mpr hi))
  exact hg (qi.symm.trans (by simp [zero]))

end CandidateII.Mixed
