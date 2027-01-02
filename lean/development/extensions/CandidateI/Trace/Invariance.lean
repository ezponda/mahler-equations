import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Lemma 5.6 (`onestepfixed`): the identity of the paragraph "Excluding invariance"

Article I, proof of Lemma 5.6. A rotation acts on `F[X]`, `F = K(z, Y)`, by a ring map `g₀` on the coefficients and by
`X_i ↦ X_i + δ_i`, where `δ_i` is the increment of the fast series `f_{*,i}`. If `a · gP = (g₀ a) · P` for all the rotations of a family, then the
homogeneous components of highest degrees `m` and `m - 1` of `P/a` give, for each monomial `X^k` of degree `m - 1`,

`∑ A_i δ_i = c - g₀ c`,  `g₀ A_i = A_i`,  with  `A_i = [X^k] ∂_{X_i} Π_m`,  `c = [X^k] Π_{m-1}`,

the same `A_i` and `c` for every rotation, and for some `X^k` the `A_i` are not all zero.

* `excluding_invariance`: for any field `F` of characteristic zero, any ring maps `g₀ : F → F` and any `δ_i` in `F`.
* `slowRotation`: the ring map of `K(z, Y)` with `z ↦ ξ z` and `Y_j ↦ Y_j + e_j`, for `ξ ≠ 0` and `e_j` in `K(z)`.
* `excluding_invariance_printed`: the case of the article, for `P` in `K[z, Y][X]`, with `A_i = a_i/a` and `c = b/a`, where `a_i`, `b` in `K[z, Y]` have
  `z`-degree at most `h` and `Y`-degree at most `D`. The increments are any elements of `K(z)`; that those of the series `y_j` and `f_{*,i}` lie in
  `K(z)` is property (F2), `CandidateI.Printed.Invariants.fixed_iff`.

In this file the degree of `P` is `m + 1` and that of `X^k` is `m`. Only Mathlib is used. The proof of Lemma 5.6 in `CandidateI.Trace.OneStep`
does not use this file: it follows another route.
-/

set_option autoImplicit false

open MvPolynomial Finset

namespace CandidateI.Trace.Invariance

noncomputable section

variable {F I : Type} [Field F] [CharZero F]

/-- The action on `F[X]` of a ring map `g₀` of the coefficients and of increments `δ`. -/
def act (g₀ : F →+* F) (δ : I → F) : MvPolynomial I F →+* MvPolynomial I F :=
  eval₂Hom (C.comp g₀) fun i => X i + C (δ i)

omit [CharZero F] in
theorem act_C (g₀ : F →+* F) (δ : I → F) (u : F) : act g₀ δ (C u) = C (g₀ u) := by simp [act]

omit [CharZero F] in
theorem act_X (g₀ : F →+* F) (δ : I → F) (i : I) : act g₀ δ (X i) = X i + C (δ i) := by simp [act]

omit [CharZero F] in
/-- The action commutes with the partial derivatives. -/
theorem pderiv_act (g₀ : F →+* F) (δ : I → F) (P : MvPolynomial I F) (i : I) :
    pderiv i (act g₀ δ P) = act g₀ δ (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => rw [act_C, pderiv_C, pderiv_C, map_zero]
  | add P Q a b => rw [map_add, map_add, map_add, map_add, a, b]
  | mul_X P j a =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, a, act_X, map_add, pderiv_C, add_zero, pderiv_X, Pi.single_apply]
    split <;> simp

omit [Field F] [CharZero F] in
theorem exists_add_single {n : I →₀ ℕ} (h : n ≠ 0) : ∃ j k, n = k + Finsupp.single j 1 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h
  exact ⟨j, n - Finsupp.single j 1, (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))).symm⟩

variable [Fintype I]

omit [CharZero F] in
/-- The constant term of `gQ` when `Q` has degree at most one. -/
theorem coeff_zero_act (g₀ : F →+* F) (δ : I → F) {Q : MvPolynomial I F} (bd : ∀ n, Q.coeff n ≠ 0 → n.degree ≤ 1) :
    (act g₀ δ Q).coeff 0 = g₀ (Q.coeff 0) + ∑ i, g₀ ((pderiv i Q).coeff 0) * δ i := by
  classical
  have h1 : (act g₀ δ Q).coeff 0 = eval₂ g₀ δ Q := by
    rw [← constantCoeff_eq, act, coe_eval₂Hom, hom_eval₂]
    congr 1
    · ext u; simp
    · funext i; simp
  let T : Finset (I →₀ ℕ) := insert 0 (univ.image fun i => Finsupp.single i 1)
  have sub : Q.support ⊆ T := by
    intro n hn
    have d := bd n (mem_support_iff.mp hn)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp d with h | h
    · rw [Finsupp.degree_eq_zero_iff] at h
      exact mem_insert.mpr (Or.inl h)
    · obtain ⟨i, k, rfl⟩ := exists_add_single (n := n) (by rintro rfl; simp at h)
      have : k = 0 := by
        rw [map_add, Finsupp.degree_single] at h
        exact (Finsupp.degree_eq_zero_iff k).mp (by omega)
      rw [this, zero_add]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  have z : (0 : I →₀ ℕ) ∉ univ.image fun i : I => Finsupp.single i 1 := by
    simp
  rw [h1, eval₂_eq', sum_subset sub fun n _ hn => by rw [notMem_support_iff.mp hn, map_zero, zero_mul], sum_insert z,
    sum_image fun i _ j _ h => Finsupp.single_left_injective one_ne_zero h]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    have p : ∏ j, δ j ^ (Finsupp.single i 1 : I →₀ ℕ) j = δ i := by
      rw [prod_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, pow_zero]) (fun h => absurd (mem_univ i) h),
        Finsupp.single_eq_same, pow_one]
    rw [p, coeff_pderiv]
    simp

/-- **Taylor's formula in the two highest degrees.** If `Q` has degree at most `|k| + 1`, then
`[X^k] gQ = g₀ [X^k] Q + ∑ g₀ ([X^k] ∂_i Q) δ_i`. -/
theorem coeff_act (g₀ : F →+* F) (δ : I → F) (k : I →₀ ℕ) {Q : MvPolynomial I F} (bd : ∀ n, Q.coeff n ≠ 0 → n.degree ≤ k.degree + 1) :
    (act g₀ δ Q).coeff k = g₀ (Q.coeff k) + ∑ i, g₀ ((pderiv i Q).coeff k) * δ i := by
  classical
  induction hd : k.degree generalizing k Q with
  | zero =>
    rw [Finsupp.degree_eq_zero_iff] at hd
    subst hd
    exact coeff_zero_act g₀ δ (by simpa using bd)
  | succ d ih =>
    have : k ≠ 0 := by rintro rfl; simp at hd
    obtain ⟨j, k', rfl⟩ := exists_add_single this
    have hk : k'.degree = d := by simpa using hd
    have h := ih k' (Q := pderiv j Q) (fun n hn => by
      rw [coeff_pderiv] at hn
      have := bd _ (left_ne_zero_of_mul hn)
      simp only [map_add, Finsupp.degree_single] at this
      omega) hk
    rw [← pderiv_act, coeff_pderiv, coeff_pderiv, map_mul] at h
    have c : g₀ ((k' j : F) + 1) = (k' j : F) + 1 := by simp
    have nz : (k' j : F) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
    have t (i : I) : (pderiv i (pderiv j Q)).coeff k' = (pderiv i Q).coeff (k' + Finsupp.single j 1) * ((k' j : F) + 1) := by
      rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm]
      rcases eq_or_ne i j with rfl | ne
      · rfl
      · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, Finsupp.single_eq_of_ne ne.symm, add_zero]
        ring
    simp only [t, map_mul, c] at h
    refine mul_right_cancel₀ nz (h.trans ?_)
    rw [add_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- **The identity of the paragraph "Excluding invariance".** `P` has degree `m + 1 > 0` in `X`, and `a · gP - (g₀ a) · P = 0` for every `ξ` of a family.
With `Π = P/a`, `A k i = [X^k] ∂_{X_i} Π_{m+1}` and `c k = [X^k] Π_m`: some `X^k` of degree `m` has `A k i ≠ 0` for some `i`; for every
`X^k` of degree `m` and every `ξ`, `g₀ (A k i) = A k i` and `∑ A k i δ_i = c k - g₀ (c k)`; and `a · A k i`, `a · c k` are the
coefficients of `∂_{X_i} P` and of `P` at `X^k`. -/
theorem excluding_invariance {Γ : Type} (g₀ : Γ → F →+* F) (δ : Γ → I → F) {P : MvPolynomial I F} {m : ℕ}
    (bd : ∀ n ∈ P.support, n.degree ≤ m + 1) (top : ∃ n ∈ P.support, n.degree = m + 1) {a : F} (ha : a ≠ 0)
    (R : ∀ ξ, C a * act (g₀ ξ) (δ ξ) P - C (g₀ ξ a) * P = 0)
    (A : (I →₀ ℕ) → I → F) (hA : ∀ k i, A k i = (pderiv i (homogeneousComponent (m + 1) (C a⁻¹ * P))).coeff k)
    (c : (I →₀ ℕ) → F) (hc : ∀ k, c k = (homogeneousComponent m (C a⁻¹ * P)).coeff k) :
    (∃ k : I →₀ ℕ, k.degree = m ∧ ∃ i, A k i ≠ 0) ∧
    ∀ k : I →₀ ℕ, k.degree = m →
      (∀ ξ, (∀ i, g₀ ξ (A k i) = A k i) ∧ ∑ i, A k i * δ ξ i = c k - g₀ ξ (c k)) ∧
      (∀ i, a * A k i = (pderiv i P).coeff k) ∧ a * c k = P.coeff k := by
  classical
  set Q : MvPolynomial I F := C a⁻¹ * P with hQ
  have bdQ (n : I →₀ ℕ) (hn : Q.coeff n ≠ 0) : n.degree ≤ m + 1 := by
    rw [hQ, coeff_C_mul] at hn
    exact bd n (mem_support_iff.mpr (right_ne_zero_of_mul hn))
  have inv (ξ : Γ) : act (g₀ ξ) (δ ξ) Q = Q := by
    have g0 : g₀ ξ a ≠ 0 := (map_ne_zero _).mpr ha
    have h := sub_eq_zero.mp (R ξ)
    have h2 : act (g₀ ξ) (δ ξ) P = C (a⁻¹ * g₀ ξ a) * P := by
      rw [C_mul, mul_assoc, ← h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
    rw [hQ, map_mul, act_C, h2, ← mul_assoc, ← C_mul, map_inv₀]
    rw [mul_comm a⁻¹, ← mul_assoc, inv_mul_cancel₀ g0, one_mul]
  have eA (k : I →₀ ℕ) (hk : k.degree = m) (i : I) : A k i = (pderiv i Q).coeff k := by
    rw [hA, coeff_pderiv, coeff_pderiv, coeff_homogeneousComponent, ite_eq_left (by simp [hk])]
  have ec (k : I →₀ ℕ) (hk : k.degree = m) : c k = Q.coeff k := by
    rw [hc, coeff_homogeneousComponent, ite_eq_left hk]
  have fix (ξ : Γ) (n : I →₀ ℕ) (hn : n.degree = m + 1) : g₀ ξ (Q.coeff n) = Q.coeff n := by
    have h := coeff_act (g₀ ξ) (δ ξ) n (Q := Q) fun n' hn' => (bdQ n' hn').trans (by omega)
    rw [inv, sum_eq_zero, add_zero] at h
    · exact h.symm
    · intro i _
      have : Q.coeff (n + Finsupp.single i 1) = 0 := by
        by_contra ne
        have := bdQ _ ne
        simp only [map_add, Finsupp.degree_single] at this
        omega
      rw [coeff_pderiv, this, zero_mul, map_zero, zero_mul]
  have fixA (k : I →₀ ℕ) (hk : k.degree = m) (ξ : Γ) (i : I) : g₀ ξ ((pderiv i Q).coeff k) = (pderiv i Q).coeff k := by
    rw [coeff_pderiv, map_mul, fix ξ _ (by simp [hk])]
    simp
  refine ⟨?_, fun k hk => ⟨fun ξ => ⟨fun i => by rw [eA k hk, fixA k hk], ?_⟩, fun i => ?_, ?_⟩⟩
  · obtain ⟨n, hn, dn⟩ := top
    have : n ≠ 0 := by rintro rfl; simp at dn
    obtain ⟨j, k, rfl⟩ := exists_add_single this
    have hk : k.degree = m := by simpa using dn
    refine ⟨k, hk, j, ?_⟩
    rw [eA k hk, coeff_pderiv, hQ, coeff_C_mul]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero ha) (mem_support_iff.mp hn)) (Nat.cast_add_one_ne_zero _)
  · have h := coeff_act (g₀ ξ) (δ ξ) k (Q := Q) fun n hn => hk ▸ bdQ n hn
    simp only [inv, fixA k hk] at h
    simp only [eA k hk, ec k hk]
    exact eq_sub_of_add_eq' h.symm
  · rw [eA k hk, hQ, pderiv_C_mul, coeff_C_mul, mul_inv_cancel_left₀ ha]
  · rw [ec k hk, hQ, coeff_C_mul, mul_inv_cancel_left₀ ha]

/-! ### The case of the article: `F = K(z, Y)` -/

section Printed

variable {K Y : Type} [Field K]

omit [CharZero F] [Fintype I] in
theorem act_injective (g₀ : F →+* F) (δ : I → F) : Function.Injective (act g₀ δ) := by
  have e : (act g₀ δ : MvPolynomial I F →+* MvPolynomial I F) = (act (RingHom.id F) δ).comp (MvPolynomial.map g₀) := by
    refine MvPolynomial.ringHom_ext (fun u => ?_) fun i => ?_
    · simp [act_C]
    · simp [act_X]
  have inv : (act (RingHom.id F) fun i => -δ i).comp (act (RingHom.id F) δ) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun u => ?_) fun i => ?_
    · simp [act_C]
    · simp [act_X, act_C]
  rw [e, RingHom.coe_comp]
  exact (Function.LeftInverse.injective (g := act (RingHom.id F) fun i => -δ i) fun P => congrArg (fun f : _ →+* _ => f P) inv).comp
    (MvPolynomial.map_injective _ g₀.injective)

/-- The rotation `z ↦ ξ z` of `K[z]`. -/
theorem rotate_injective {ξ : K} (hξ : ξ ≠ 0) : Function.Injective (Polynomial.compRingHom (Polynomial.C ξ * Polynomial.X)) := by
  refine Function.LeftInverse.injective (g := Polynomial.compRingHom (Polynomial.C ξ⁻¹ * Polynomial.X)) fun p => ?_
  simp only [Polynomial.coe_compRingHom_apply, Polynomial.comp_assoc]
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hξ, Polynomial.C_1, one_mul,
    Polynomial.comp_X]

/-- The rotation `z ↦ ξ z` of `K(z)`. -/
def rotateRat (ξ : K) (hξ : ξ ≠ 0) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (A := Polynomial K) (g := (algebraMap (Polynomial K) (RatFunc K)).comp (Polynomial.compRingHom (Polynomial.C ξ * Polynomial.X)))
    ((IsFractionRing.injective (Polynomial K) (RatFunc K)).comp (rotate_injective hξ))

theorem rotateRat_algebraMap (ξ : K) (hξ : ξ ≠ 0) (p : Polynomial K) :
    rotateRat ξ hξ (algebraMap _ _ p) = algebraMap _ _ (p.comp (Polynomial.C ξ * Polynomial.X)) :=
  IsFractionRing.lift_algebraMap _ p

variable (K Y) in
/-- The field `K(z, Y)`, as the field of fractions of `K(z)[Y]`. -/
abbrev SlowField := FractionRing (MvPolynomial Y (RatFunc K))

/-- The elements of `K[z, Y]` in `K(z, Y)`. -/
def toField : MvPolynomial Y (Polynomial K) →+* SlowField K Y :=
  (algebraMap (MvPolynomial Y (RatFunc K)) (SlowField K Y)).comp (MvPolynomial.map (algebraMap (Polynomial K) (RatFunc K)))

/-- The elements of `K(z)` in `K(z, Y)`. -/
def ratToField : RatFunc K →+* SlowField K Y := (algebraMap (MvPolynomial Y (RatFunc K)) (SlowField K Y)).comp C

theorem toField_injective : Function.Injective (toField : MvPolynomial Y (Polynomial K) →+* SlowField K Y) :=
  (IsFractionRing.injective (MvPolynomial Y (RatFunc K)) (SlowField K Y)).comp
    (MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial K) (RatFunc K)))

/-- The action `g₀` on `K(z, Y)`: `z ↦ ξ z` and `Y_j ↦ Y_j + e_j`, with `e_j` in `K(z)`. -/
def slowRotation (ξ : K) (hξ : ξ ≠ 0) (e : Y → RatFunc K) : SlowField K Y →+* SlowField K Y :=
  IsFractionRing.lift (A := MvPolynomial Y (RatFunc K)) (g := (algebraMap _ (SlowField K Y)).comp (act (rotateRat ξ hξ) e))
    ((IsFractionRing.injective (MvPolynomial Y (RatFunc K)) (SlowField K Y)).comp (act_injective _ _))

theorem slowRotation_rat (ξ : K) (hξ : ξ ≠ 0) (e : Y → RatFunc K) (u : RatFunc K) :
    slowRotation ξ hξ e (ratToField u) = ratToField (rotateRat ξ hξ u) := by
  rw [ratToField, RingHom.comp_apply, slowRotation, IsFractionRing.lift_algebraMap, RingHom.comp_apply, act_C, RingHom.comp_apply]

theorem slowRotation_Y (ξ : K) (hξ : ξ ≠ 0) (e : Y → RatFunc K) (j : Y) :
    slowRotation ξ hξ e (toField (X j)) = toField (X j) + ratToField (e j) := by
  rw [toField, RingHom.comp_apply, map_X, slowRotation, IsFractionRing.lift_algebraMap, RingHom.comp_apply, act_X, map_add, ratToField,
    RingHom.comp_apply]

variable [CharZero K]

/-- **The identity of the paragraph "Excluding invariance", as printed.** `P` is in `K[z, Y][X]`, of degree `m + 1 > 0` in `X`, of `z`-degree at most `h` and with
coefficients of `Y`-degree at most `D`; `a ≠ 0` in `K[z, Y]`. The rotation `γ` acts by `z ↦ ξ z`, `Y_j ↦ Y_j + e_j`, `X_i ↦ X_i + δ_i` with increments in
`K(z)`, and `R_γ = a · gP - (g₀ a) · P = 0` for every `γ` of the family. With `Π = P/a` there are a monomial `X^k` of degree `m` and `a_i`, `b` in `K[z, Y]` within the
same bounds, not all `a_i` zero, such that `A_i = a_i/a = [X^k] ∂_{X_i} Π_{m+1}` and `c = b/a = [X^k] Π_m` satisfy, for every `γ`,
`g₀ A_i = A_i` and `∑ A_i δ_i = c - g₀ c`. -/
theorem excluding_invariance_printed {Γ : Type} (ξ : Γ → K) (hξ : ∀ γ, ξ γ ≠ 0) (e : Γ → Y → RatFunc K) (δ : Γ → I → RatFunc K)
    {P : MvPolynomial I (MvPolynomial Y (Polynomial K))} {m h D : ℕ}
    (bd : ∀ n ∈ P.support, n.degree ≤ m + 1) (top : ∃ n ∈ P.support, n.degree = m + 1)
    (hz : ∀ n y, ((P.coeff n).coeff y).natDegree ≤ h) (hY : ∀ n, (P.coeff n).totalDegree ≤ D)
    {a : MvPolynomial Y (Polynomial K)} (ha : a ≠ 0)
    (R : ∀ γ, C (toField a) * act (slowRotation (ξ γ) (hξ γ) (e γ)) (fun i => ratToField (δ γ i)) (MvPolynomial.map toField P) -
      C (slowRotation (ξ γ) (hξ γ) (e γ) (toField a)) * MvPolynomial.map toField P = 0) :
    ∃ (k : I →₀ ℕ) (α : I → MvPolynomial Y (Polynomial K)) (b : MvPolynomial Y (Polynomial K)),
      k.degree = m ∧ (∃ i, α i ≠ 0) ∧
      (∀ i, (∀ y, ((α i).coeff y).natDegree ≤ h) ∧ (α i).totalDegree ≤ D) ∧ (∀ y, (b.coeff y).natDegree ≤ h) ∧ b.totalDegree ≤ D ∧
      (∀ i, toField (α i) / toField a =
        (pderiv i (homogeneousComponent (m + 1) (C (toField a)⁻¹ * MvPolynomial.map toField P))).coeff k) ∧
      toField b / toField a = (homogeneousComponent m (C (toField a)⁻¹ * MvPolynomial.map toField P)).coeff k ∧
      ∀ γ, let g₀ := slowRotation (ξ γ) (hξ γ) (e γ)
        (∀ i, g₀ (toField (α i) / toField a) = toField (α i) / toField a) ∧
        ∑ i, toField (α i) / toField a * ratToField (δ γ i) = toField b / toField a - g₀ (toField b / toField a) := by
  have : CharZero (SlowField K Y) :=
    charZero_of_injective_ringHom ((ratToField (K := K) (Y := Y)).comp (algebraMap K (RatFunc K))).injective
  have inj := toField_injective (K := K) (Y := Y)
  have a0 : toField a ≠ 0 := (map_ne_zero_iff _ inj).mpr ha
  have supp : (MvPolynomial.map toField P).support = P.support := MvPolynomial.support_map_of_injective P inj
  obtain ⟨⟨k, hk, i, hi⟩, all⟩ := excluding_invariance (fun γ => slowRotation (ξ γ) (hξ γ) (e γ)) (fun γ i => ratToField (δ γ i))
    (P := MvPolynomial.map toField P) (m := m) (by rwa [supp]) (by rwa [supp]) a0 R _ (fun _ _ => rfl) _ (fun _ => rfl)
  obtain ⟨id, eA, ec⟩ := all k hk
  have hA (i : I) : toField ((pderiv i P).coeff k) / toField a =
      (pderiv i (homogeneousComponent (m + 1) (C (toField a)⁻¹ * MvPolynomial.map toField P))).coeff k := by
    rw [div_eq_iff a0, mul_comm, eA i, pderiv_map, MvPolynomial.coeff_map]
  have hc : toField (P.coeff k) / toField a = (homogeneousComponent m (C (toField a)⁻¹ * MvPolynomial.map toField P)).coeff k := by
    rw [div_eq_iff a0, mul_comm, ec, MvPolynomial.coeff_map]
  have cast (n : ℕ) : ((n : MvPolynomial Y (Polynomial K)) + 1) = C (Polynomial.C ((n : K) + 1)) := by simp
  refine ⟨k, fun i => (pderiv i P).coeff k, P.coeff k, hk, ⟨i, fun z => hi ?_⟩, fun i => ⟨fun y => ?_, ?_⟩, hz k, hY k, hA, hc, fun γ => ?_⟩
  · rw [← hA, show (pderiv i P).coeff k = 0 from z, map_zero, zero_div]
  · change (((pderiv i P).coeff k).coeff y).natDegree ≤ h
    rw [coeff_pderiv, cast, mul_comm, coeff_C_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hz _ _)
  · change ((pderiv i P).coeff k).totalDegree ≤ D
    rw [coeff_pderiv, cast]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, add_zero]
    exact hY _
  · simp only [hA, hc]
    exact id γ

end Printed

end

end CandidateI.Trace.Invariance
