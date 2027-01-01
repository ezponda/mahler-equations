import Mathlib

/-!
# Algebraic relations between functions that change by rational functions

`exists_linear_relation` is the argument in the last paragraph of the proof of Proposition 17.2 of Article I in
general form. Let `k ⊆ L` be fields of characteristic zero, let `t_g` be endomorphisms of `L` that map `k` to
`k`, and suppose that the elements of `L` fixed by all `t_g` lie in a subfield `K₀` of `k`. If
`t_g(F_i) - F_i ∈ k` for finitely many `F_i ∈ L` and the `F_i` are algebraically dependent over `k`, some
nontrivial combination of them with coefficients in `K₀` lies in `k`.

* `shift`: the operation `P(Y) ↦ (t_g P)(Y + R_g)`, which preserves the relations.
* `exists_invariant`: a nonzero relation of least degree, with the least number of terms of top degree and one
  coefficient equal to `1`, is fixed by all these operations.
* `exists_affine`: a nonconstant fixed polynomial of least degree has degree one, since its partial derivatives
  are fixed.

The paper orders the monomials by the graded lexicographic order; here the number of terms of top degree
replaces it.
-/

set_option autoImplicit false
open MvPolynomial Finset
open scoped Classical

namespace CandidateI.Orbits.Cocycles
noncomputable section

section Low
variable {k n : Type*} [CommRing k]

/-- All monomials of `P` have degree less than `d`. -/
def Low (d : ℕ) (P : MvPolynomial n k) : Prop := ∀ m : n →₀ ℕ, d ≤ m.degree → P.coeff m = 0

theorem Low.mono {d e : ℕ} (h : d ≤ e) {P : MvPolynomial n k} (hP : Low d P) : Low e P :=
  fun m hm => hP m (h.trans hm)

theorem Low.add {d : ℕ} {P Q : MvPolynomial n k} (hP : Low d P) (hQ : Low d Q) : Low d (P + Q) :=
  fun m hm => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP m hm, hQ m hm, add_zero]

theorem Low.sub {d : ℕ} {P Q : MvPolynomial n k} (hP : Low d P) (hQ : Low d Q) : Low d (P - Q) :=
  fun m hm => by rw [coeff_sub, hP m hm, hQ m hm, sub_zero]

theorem Low.const_mul {d : ℕ} (a : k) {P : MvPolynomial n k} (hP : Low d P) : Low d (C a * P) :=
  fun m hm => by rw [coeff_C_mul, hP m hm, mul_zero]

theorem Low.sum {ι : Type*} {d : ℕ} (s : Finset ι) (P : ι → MvPolynomial n k) (h : ∀ i ∈ s, Low d (P i)) :
    Low d (∑ i ∈ s, P i) :=
  fun m hm => by rw [coeff_sum]; exact Finset.sum_eq_zero fun i hi => h i hi m hm

theorem Low.X_mul {d : ℕ} (i : n) {P : MvPolynomial n k} (hP : Low d P) : Low (d + 1) (X i * P) := by
  intro m hm
  rw [coeff_X_mul']
  split_ifs with h
  · apply hP
    have le : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp h))
    have e : (m - Finsupp.single i 1).degree + 1 = m.degree := by
      conv_rhs => rw [← tsub_add_cancel_of_le le, map_add, Finsupp.degree_single]
    omega
  · rfl

theorem low_zero {P : MvPolynomial n k} (h : Low 0 P) : P = 0 :=
  MvPolynomial.ext _ _ fun m => by rw [h m (Nat.zero_le _)]; rfl

theorem exists_low (P : MvPolynomial n k) : ∃ d, Low d P := by
  refine ⟨P.support.sup Finsupp.degree + 1, fun m hm => ?_⟩
  by_contra h
  have := Finset.le_sup (f := Finsupp.degree) (mem_support_iff.mpr h)
  omega

theorem low_monomial (m : n →₀ ℕ) : Low (m.degree + 1) (monomial m (1 : k)) := by
  intro m' hm'
  rw [coeff_monomial]
  split_ifs with h
  · subst h
    omega
  · rfl

theorem pderiv_low {d : ℕ} (i : n) {P : MvPolynomial n k} (hP : Low (d + 1) P) : Low d (pderiv i P) := by
  intro m hm
  rw [coeff_pderiv, hP _ (by rw [map_add, Finsupp.degree_single]; omega)]
  simp

/-- In characteristic zero a polynomial whose partial derivatives vanish is constant. -/
theorem constant_of_pderiv [IsDomain k] [CharZero k] {P : MvPolynomial n k} (h : ∀ i, pderiv i P = 0) :
    P = C (P.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! all
      exact hm (Finsupp.ext fun i => (all i).symm)
    have le : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have e := congrArg (fun Q : MvPolynomial n k => Q.coeff (m - Finsupp.single i 1)) (h i)
    beta_reduce at e
    rw [coeff_pderiv, tsub_add_cancel_of_le le, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at e
    rcases mul_eq_zero.mp e with z | z
    · exact z
    · exact absurd z (Nat.cast_add_one_ne_zero _)

/-- A set of polynomials closed under partial derivatives that contains no nonzero constant is `{0}` or empty. -/
theorem eq_zero_of_pderiv_closed [IsDomain k] [CharZero k] (J : Set (MvPolynomial n k))
    (closed : ∀ P ∈ J, ∀ i, pderiv i P ∈ J) (const : ∀ a : k, C a ∈ J → a = 0) :
    ∀ P ∈ J, P = 0 := by
  have main : ∀ d, ∀ P ∈ J, Low d P → P = 0 := by
    intro d
    induction d with
    | zero => exact fun P _ h => low_zero h
    | succ d ih =>
      intro P hP hd
      have e := constant_of_pderiv fun i => ih _ (closed P hP i) (pderiv_low i hd)
      rw [e] at hP ⊢
      rw [const _ hP, map_zero]
  intro P hP
  obtain ⟨d, hd⟩ := exists_low P
  exact main d P hP hd

end Low

section Shift
variable {k n : Type*} [CommRing k]

/-- `P(Y) ↦ (s P)(Y + R)`, where `s` acts on the coefficients. -/
def shift (s : k →+* k) (R : n → k) : MvPolynomial n k →+* MvPolynomial n k :=
  eval₂Hom (C.comp s) fun i => X i + C (R i)

variable (s : k →+* k) (R : n → k)

theorem shift_C (a : k) : shift s R (C a) = C (s a) := by simp [shift]

theorem shift_X (i : n) : shift s R (X i) = X i + C (R i) := by simp [shift]

theorem shift_monomial (d : ℕ) : ∀ m : n →₀ ℕ, m.degree = d →
    Low d (shift s R (monomial m 1) - monomial m 1) := by
  induction d with
  | zero =>
    intro m hm
    have z : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
    subst z
    have e : (monomial 0 (1 : k) : MvPolynomial n k) = 1 := rfl
    rw [e, map_one, sub_self]
    exact fun _ _ => rfl
  | succ d ih =>
    intro m hm
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! all
      have z : m = 0 := Finsupp.ext all
      rw [z, map_zero] at hm
      omega
    have le : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    set m' := m - Finsupp.single i 1 with hm'
    have split : m = Finsupp.single i 1 + m' := (add_tsub_cancel_of_le le).symm
    have deg : m'.degree = d := by
      rw [split, map_add, Finsupp.degree_single] at hm
      omega
    have e : (monomial m (1 : k) : MvPolynomial n k) = X i * monomial m' 1 := by
      rw [split, X, monomial_mul_monomial, one_mul]
    have expand : shift s R (monomial m 1) - monomial m 1 =
        X i * (shift s R (monomial m' 1) - monomial m' 1) +
          C (R i) * ((shift s R (monomial m' 1) - monomial m' 1) + monomial m' 1) := by
      rw [e, map_mul, shift_X]
      ring
    rw [expand]
    exact ((ih m' deg).X_mul i).add
      ((((ih m' deg).mono d.le_succ).add (deg ▸ low_monomial m')).const_mul _)

/-- The shift changes the terms of top degree only through the action on the coefficients. -/
theorem shift_top {d : ℕ} {P : MvPolynomial n k} (hP : Low (d + 1) P) :
    Low d (shift s R P - MvPolynomial.map s P) := by
  have e : shift s R P - MvPolynomial.map s P =
      ∑ m ∈ P.support, C (s (P.coeff m)) * (shift s R (monomial m 1) - monomial m 1) := by
    conv_lhs => rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h : (monomial m (P.coeff m) : MvPolynomial n k) = C (P.coeff m) * monomial m 1 := by
      rw [C_mul_monomial, mul_one]
    rw [h, map_mul, map_mul, shift_C, map_C, map_monomial, map_one s]
    ring
  rw [e]
  refine Low.sum _ _ fun m hm => ((shift_monomial s R m.degree m rfl).mono ?_).const_mul _
  by_contra! lt
  exact mem_support_iff.mp hm (hP m lt)

theorem shift_low {d : ℕ} {P : MvPolynomial n k} (hP : Low (d + 1) P) : Low (d + 1) (shift s R P) := by
  have h : Low (d + 1) (MvPolynomial.map s P) := fun m hm => by rw [coeff_map, hP m hm, map_zero]
  have e : shift s R P = (shift s R P - MvPolynomial.map s P) + MvPolynomial.map s P := by ring
  rw [e]
  exact ((shift_top s R hP).mono d.le_succ).add h

theorem shift_coeff {d : ℕ} {P : MvPolynomial n k} (hP : Low (d + 1) P) {m : n →₀ ℕ} (hm : m.degree = d) :
    (shift s R P).coeff m = s (P.coeff m) := by
  have h := shift_top s R hP m hm.ge
  rwa [coeff_sub, coeff_map, sub_eq_zero] at h

theorem pderiv_shift (i : n) (P : MvPolynomial n k) :
    pderiv i (shift s R P) = shift s R (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [shift_C, pderiv_C, pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    have hX : pderiv i (X j + C (R j) : MvPolynomial n k) = pderiv i (X j) := by
      rw [map_add, pderiv_C, add_zero]
    have hs : shift s R (pderiv i (X j)) = pderiv i (X j : MvPolynomial n k) := by
      rw [pderiv_X]
      by_cases h : j = i
      · subst h
        rw [Pi.single_eq_same, map_one]
      · rw [Pi.single_eq_of_ne h, map_zero]
    rw [map_mul, shift_X, pderiv_mul, hX, hp, pderiv_mul, map_add, map_mul, map_mul, shift_X, hs]

end Shift

section Descent
variable {k L Γ n : Type*} [Field k] [CharZero k] [Field L] [Algebra k L] (s : Γ → k →+* k) (t : Γ → L →+* L)
  (comm : ∀ g x, t g (algebraMap k L x) = algebraMap k L (s g x)) (F : n → L) (R : Γ → n → k)
  (hR : ∀ g i, t g (F i) = F i + algebraMap k L (R g i))
include comm hR

omit [CharZero k] in
theorem aeval_shift (g : Γ) (P : MvPolynomial n k) : aeval F (shift (s g) (R g) P) = t g (aeval F P) := by
  have e : (aeval F : MvPolynomial n k →ₐ[k] L).toRingHom.comp (shift (s g) (R g)) =
      (t g).comp (aeval F : MvPolynomial n k →ₐ[k] L).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change aeval F (shift (s g) (R g) (C a)) = t g (aeval F (C a))
      rw [shift_C, aeval_C, aeval_C, comm]
    · intro i
      change aeval F (shift (s g) (R g) (X i)) = t g (aeval F (X i))
      rw [shift_X, map_add, aeval_X, aeval_C, hR]
  exact DFunLike.congr_fun e P

omit [CharZero k] in
/-- Among the relations there is a nonconstant one that all shifts fix. -/
theorem exists_invariant (dep : ¬ AlgebraicIndependent k F) :
    ∃ P : MvPolynomial n k, (∀ a, P ≠ C a) ∧ ∀ g, shift (s g) (R g) P = P := by
  have some : ∃ d, ∃ P : MvPolynomial n k, P ≠ 0 ∧ aeval F P = 0 ∧ Low (d + 1) P := by
    rw [algebraicIndependent_iff] at dep
    push Not at dep
    obtain ⟨P, zero, ne⟩ := dep
    obtain ⟨d, hd⟩ := exists_low P
    exact ⟨d, P, ne, zero, hd.mono d.le_succ⟩
  let d := Nat.find some
  have least (Q : MvPolynomial n k) (zero : aeval F Q = 0) (low : Low d Q) : Q = 0 := by
    by_contra ne
    rcases Nat.eq_zero_or_pos d with h | h
    · exact ne (low_zero (h ▸ low))
    · refine Nat.find_min some (Nat.sub_lt h one_pos) ⟨Q, ne, zero, ?_⟩
      rw [show Nat.find some - 1 + 1 = d from Nat.sub_add_cancel h]
      exact low
  let top (P : MvPolynomial n k) : Finset (n →₀ ℕ) := P.support.filter fun m => m.degree = d
  let good : Set (MvPolynomial n k) := {P | P ≠ 0 ∧ aeval F P = 0 ∧ Low (d + 1) P}
  obtain ⟨P, ⟨ne, zero, low⟩, min⟩ :=
    (measure fun P : MvPolynomial n k => (top P).card).wf.has_min good (Nat.find_spec some)
  obtain ⟨m₀, h₀, d₀⟩ : ∃ m, P.coeff m ≠ 0 ∧ m.degree = d := by
    by_contra! all
    refine ne (least P zero fun m hm => ?_)
    by_contra h
    rcases hm.eq_or_lt with e | lt
    · exact all m h e.symm
    · exact h (low m lt)
  let a := P.coeff m₀
  let P₁ := C a⁻¹ * P
  have coeff₁ (m : n →₀ ℕ) : P₁.coeff m = a⁻¹ * P.coeff m := coeff_C_mul m _ _
  have zero₁ : aeval F P₁ = 0 := by rw [map_mul, zero, mul_zero]
  have low₁ : Low (d + 1) P₁ := low.const_mul _
  have one : P₁.coeff m₀ = 1 := by rw [coeff₁]; exact inv_mul_cancel₀ h₀
  refine ⟨P₁, fun b hb => ?_, fun g => ?_⟩
  · rw [hb, aeval_C] at zero₁
    have hb0 : b = 0 := (algebraMap k L).injective (by rw [zero₁, map_zero])
    rw [hb, hb0, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at one
    exact zero_ne_one one
  · by_contra h
    have ne₂ : shift (s g) (R g) P₁ - P₁ ≠ 0 := sub_ne_zero.mpr h
    refine min (shift (s g) (R g) P₁ - P₁) ⟨ne₂, ?_, (shift_low _ _ low₁).sub low₁⟩ ?_
    · rw [map_sub, aeval_shift s t comm F R hR, zero₁, map_zero, sub_zero]
    · change (top _).card < (top P).card
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun m hm => ?_) |>.mpr
        ⟨m₀, Finset.mem_filter.mpr ⟨mem_support_iff.mpr h₀, d₀⟩, fun hm => ?_⟩)
      · obtain ⟨hm, dm⟩ := Finset.mem_filter.mp hm
        refine Finset.mem_filter.mpr ⟨mem_support_iff.mpr fun z => mem_support_iff.mp hm ?_, dm⟩
        rw [coeff_sub, shift_coeff _ _ low₁ dm, coeff₁, z, mul_zero, map_zero, sub_zero]
      · obtain ⟨hm, _⟩ := Finset.mem_filter.mp hm
        refine mem_support_iff.mp hm ?_
        rw [coeff_sub, shift_coeff _ _ low₁ d₀, one, map_one, sub_self]

omit comm hR in
/-- A fixed nonconstant polynomial of least degree is affine, with fixed linear coefficients. -/
theorem exists_affine [Fintype n]
    (inv : ∃ P : MvPolynomial n k, (∀ a, P ≠ C a) ∧ ∀ g, shift (s g) (R g) P = P) :
    ∃ (a : n → k) (b : k), a ≠ 0 ∧ (∀ g i, s g (a i) = a i) ∧
      ∀ g, shift (s g) (R g) (∑ i, C (a i) * X i + C b) = ∑ i, C (a i) * X i + C b := by
  have some : ∃ d, ∃ P : MvPolynomial n k, (∀ a, P ≠ C a) ∧ (∀ g, shift (s g) (R g) P = P) ∧ Low d P := by
    obtain ⟨P, h, h'⟩ := inv
    obtain ⟨d, hd⟩ := exists_low P
    exact ⟨d, P, h, h', hd⟩
  obtain ⟨P, ne, fix, low⟩ := Nat.find_spec some
  set d := Nat.find some with hd
  have dpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · exact absurd (low_zero (h ▸ low)) (by simpa using ne 0)
    · exact h
  have der (i : n) : ∃ a, pderiv i P = C a := by
    by_contra! all
    refine Nat.find_min some (Nat.sub_lt dpos one_pos)
      ⟨pderiv i P, all, fun g => by rw [← pderiv_shift, fix], pderiv_low i ?_⟩
    rw [show Nat.find some - 1 + 1 = d from Nat.sub_add_cancel dpos]
    exact low
  choose a ha using der
  have shape : P = ∑ i, C (a i) * X i + C ((P - ∑ i, C (a i) * X i).coeff 0) := by
    have h := constant_of_pderiv (P := P - ∑ i, C (a i) * X i) fun i => by
      rw [map_sub, ha, map_sum, sub_eq_zero]
      rw [Finset.sum_eq_single i]
      · rw [pderiv_C_mul, pderiv_X_self, mul_one]
      · intro j _ hj
        rw [pderiv_C_mul, pderiv_X_of_ne hj, mul_zero]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [← h]
    ring
  refine ⟨a, (P - ∑ i, C (a i) * X i).coeff 0, fun h => ?_, fun g i => ?_, fun g => ?_⟩
  · refine ne ((P - ∑ i, C (a i) * X i).coeff 0) (shape.trans ?_)
    simp [h]
  · have e := pderiv_shift (s g) (R g) i P
    rw [fix, ha, shift_C] at e
    exact (C_injective n k e).symm
  · rw [← shape]
    exact fix g

/-- **Algebraic relations from linear ones.** If the elements of `L` fixed by all `t_g` come from the field `K₀`
and `t_g(F_i) - F_i ∈ k`, algebraic dependence of the `F_i` over `k` gives a nontrivial combination with
coefficients in `K₀` that lies in `k`. -/
theorem exists_linear_relation [Fintype n] {K₀ : Type*} [Field K₀] [Algebra K₀ k]
    (fixed : ∀ x : L, (∀ g, t g x = x) → ∃ a : K₀, algebraMap k L (algebraMap K₀ k a) = x)
    (dep : ¬ AlgebraicIndependent k F) :
    ∃ c : n → K₀, c ≠ 0 ∧ ∃ v : k,
      ∑ i, algebraMap k L (algebraMap K₀ k (c i)) * F i = algebraMap k L v := by
  obtain ⟨a, b, ne, coef, fix⟩ := exists_affine s R (exists_invariant s t comm F R hR dep)
  have read (i : n) : ∃ c : K₀, algebraMap K₀ k c = a i := by
    obtain ⟨c, hc⟩ := fixed (algebraMap k L (a i)) fun g => by rw [comm, coef]
    exact ⟨c, (algebraMap k L).injective hc⟩
  choose c hc using read
  have value : aeval F (∑ i, C (a i) * X i + C b) = ∑ i, algebraMap k L (a i) * F i + algebraMap k L b := by
    simp only [map_add, map_sum, map_mul, aeval_C, aeval_X]
  obtain ⟨w, hw⟩ := fixed (aeval F (∑ i, C (a i) * X i + C b)) fun g => by
    rw [← aeval_shift s t comm F R hR, fix]
  refine ⟨c, fun h => ne (funext fun i => ?_), algebraMap K₀ k w - b, ?_⟩
  · rw [← hc, h, Pi.zero_apply, map_zero, Pi.zero_apply]
  · rw [map_sub, hw, value, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]

end Descent

end
end CandidateI.Orbits.Cocycles
