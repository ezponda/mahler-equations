import CandidateI.Printed.Elimination

/-!
# Lemma 5.10 (`rotatedelim`): elimination after rotation

Article I, Section 5 (`elimination.tex`, lines 43 to 71). Let `y, x` be tuples of power series of lengths
`a, r`, let `ξ_1 = 1, …, ξ_k` be roots of unity with `y(ξ_i z) - y(z) = A_i(z)/Q_i(z)`, `Q_i(0) ≠ 0`, the
entries of `A_i` and `Q_i` of degree at most `b₀`, and put `u_i = x(ξ_i z) - x(z)`. For `U ∈ K[z, Y, X]` of
positive `X`-degree, `z`-degree at most `h` and tuple degree at most `d` there are nonzero `D, B` of
`z`-degree at most `kl(h + d b₀)` and tuple degree at most `kld` with
`ord₀ U(z, y, x) ≤ ord₀ D(z, y) + ord₀ B(z, u_2, …, u_k)`.

The proof is the printed one: Principle 5.9 is applied to
`P_i(z, Y, X_i) = Q_i(z)^d U(ξ_i z, Y + A_i(z)/Q_i(z), X_i)`.
-/

set_option autoImplicit false

open ArticleI MvPolynomial I6B.Elim
open scoped Classical

noncomputable section
namespace CandidateI.Printed.Elimination

variable {a r k d h b₀ : ℕ}

theorem good_sum {ι : Type} {T : Finset ι} {p : ι → Common a} (hp : ∀ i ∈ T, Good h d (p i)) :
    Good h d (∑ i ∈ T, p i) := by
  refine ⟨totalDegree_finsetSum_le fun i hi => (hp i hi).1, fun m => ?_⟩
  rw [coeff_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => (hp i hi).2 m

theorem good_C {c : Polynomial K} (hc : c.natDegree ≤ h) : Good h 0 (C c : Common a) := by
  refine ⟨(totalDegree_C c).le, fun m => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

theorem good_mono {h' d' : ℕ} {p : Common a} (hp : Good h d p) (hh : h ≤ h') (hd : d ≤ d') :
    Good h' d' p := ⟨hp.1.trans hd, fun m => (hp.2 m).trans hh⟩

/-- `Q Y_j + A_j`. -/
def shiftVar (A : Fin a → Polynomial K) (Q : Polynomial K) (j : Fin a) : Common a :=
  C Q * X j + C (A j)

theorem good_shiftVar {A : Fin a → Polynomial K} {Q : Polynomial K} (hQ : Q.natDegree ≤ b₀)
    (hA : ∀ j, (A j).natDegree ≤ b₀) (j : Fin a) : Good b₀ 1 (shiftVar A Q j) := by
  have hX : Good 0 1 (X j : Common a) := by
    refine ⟨(totalDegree_X j).le, fun m => ?_⟩
    rw [coeff_X]
    split_ifs <;> simp
  have h1 : Good b₀ 1 (C Q * X j : Common a) := by simpa using (good_C hQ).mul hX
  have h2 : Good b₀ 1 (C (A j) : Common a) := good_mono (good_C (hA j)) le_rfl zero_le_one
  refine ⟨(totalDegree_add _ _).trans (max_le h1.1 h2.1), fun m => ?_⟩
  change ((C Q * X j : Common a).coeff m + (C (A j) : Common a).coeff m).natDegree ≤ b₀
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (h1.2 m) (h2.2 m))

theorem good_shiftProd {A : Fin a → Polynomial K} {Q : Polynomial K} (hQ : Q.natDegree ≤ b₀)
    (hA : ∀ j, (A j).natDegree ≤ b₀) (t : Fin a →₀ ℕ) (T : Finset (Fin a)) :
    Good (b₀ * ∑ j ∈ T, t j) (∑ j ∈ T, t j) (∏ j ∈ T, shiftVar A Q j ^ t j) := by
  induction T using Finset.induction_on with
  | empty => simpa using (good_one (a := a))
  | insert j T hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Nat.mul_add]
    have := (good_shiftVar hQ hA j).pow (t j)
    rw [one_mul] at this
    exact this.mul ih

/-- `Q(z)^d p(ξ z, Y + A(z)/Q(z))`. -/
def turned (d : ℕ) (ξ : K) (A : Fin a → Polynomial K) (Q : Polynomial K) (p : Common a) : Common a :=
  ∑ t ∈ p.support, C (Q ^ (d - ∑ j, t j) * (p.coeff t).comp (Polynomial.C ξ * Polynomial.X)) *
    ∏ j, shiftVar A Q j ^ t j

theorem sum_le {p : Common a} (hp : p.totalDegree ≤ d) {t : Fin a →₀ ℕ} (ht : t ∈ p.support) :
    ∑ j, t j ≤ d := by
  have := (le_totalDegree ht).trans hp
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

theorem turned_good {ξ : K} {A : Fin a → Polynomial K} {Q : Polynomial K} (hQ : Q.natDegree ≤ b₀)
    (hA : ∀ j, (A j).natDegree ≤ b₀) {p : Common a} (hp : Good h d p) :
    Good (h + d * b₀) d (turned d ξ A Q p) := by
  refine good_sum fun t ht => ?_
  have le := sum_le hp.1 ht
  have cost : (Q ^ (d - ∑ j, t j) * (p.coeff t).comp (Polynomial.C ξ * Polynomial.X)).natDegree ≤
      (d - ∑ j, t j) * b₀ + h := by
    refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
    · exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hQ)
    · refine Polynomial.natDegree_comp_le.trans ?_
      calc (p.coeff t).natDegree * (Polynomial.C ξ * Polynomial.X).natDegree
          ≤ (p.coeff t).natDegree * 1 := Nat.mul_le_mul_left _ ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
        _ ≤ h := by rw [mul_one]; exact hp.2 t
  refine good_mono ((good_C cost).mul (good_shiftProd hQ hA t Finset.univ)) ?_ ?_
  · have : (d - ∑ j, t j) * b₀ + b₀ * ∑ j, t j = d * b₀ := by
      rw [mul_comm b₀, ← Nat.add_mul, Nat.sub_add_cancel le]
    omega
  · omega

/-- `c(z) ↦ c(ξ z)`. -/
def turn (ξ : K) : Polynomial K →+* Polynomial K :=
  Polynomial.compRingHom (Polynomial.C ξ * Polynomial.X)

theorem turn_injective {ξ : K} (hξ : ξ ≠ 0) : Function.Injective (turn ξ) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  apply Polynomial.ext
  intro n
  have h := congrArg (fun q => Polynomial.coeff q n) hc
  change ((c.comp (Polynomial.C ξ * Polynomial.X)).coeff n) = (0 : Polynomial K).coeff n at h
  rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_zero] at h
  rw [Polynomial.coeff_zero]
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hξ)

/-- Translation is invertible over a field containing `K[z]`, so a nonzero polynomial stays nonzero. -/
theorem turned_ne_of_field {F : Type} [Field F] (ι : Polynomial K →+* F) (hι : Function.Injective ι)
    {ξ : K} (hξ : ξ ≠ 0) (A : Fin a → Polynomial K) {Q : Polynomial K} (hQ : Q ≠ 0)
    {p : Common a} (hp : p.totalDegree ≤ d) (p0 : p ≠ 0) : turned d ξ A Q p ≠ 0 := by
  let ρ := turn ξ
  have hρ : Function.Injective ρ := turn_injective hξ
  have q0 : ι Q ≠ 0 := fun z => hQ (hι (z.trans (map_zero ι).symm))
  let b : Fin a → F := fun j => ι (A j) / ι Q
  let shift : (Fin a → F) → MvPolynomial (Fin a) F →ₐ[F] MvPolynomial (Fin a) F :=
    fun b => aeval fun j => X j + C (b j)
  have back (P : MvPolynomial (Fin a) F) : shift (fun j => -b j) (shift b P) = P := by
    have : (shift fun j => -b j).comp (shift b) = AlgHom.id F _ := algHom_ext fun j => by
      change shift (fun j => -b j) (shift b (X j)) = X j
      simp only [shift, aeval_X, map_add, algHom_C, algebraMap_eq, C_neg]
      ring
    exact DFunLike.congr_fun this P
  have key : map ι (turned d ξ A Q p) = C (ι Q ^ d) * shift b (map (ι.comp ρ) p) := by
    conv_rhs => rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
    rw [turned, map_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have var (j) : map ι (shiftVar A Q j) = C (ι Q) * (X j + C (b j)) := by
      rw [shiftVar, map_add, map_mul, map_C, map_C, map_X, mul_add, ← C_mul,
        mul_div_cancel₀ _ q0]
    rw [map_mul, map_prod, map_C, map_monomial]
    simp only [map_pow, var, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    change _ = (C (ι Q) : MvPolynomial (Fin a) F) ^ d *
      aeval (fun j => X j + C (b j)) (monomial t (ι (ρ (p.coeff t))))
    have total : (C (ι Q) : MvPolynomial (Fin a) F) ^ d =
        C (ι Q) ^ (d - ∑ j, t j) * C (ι Q) ^ ∑ j, t j := by
      rw [← pow_add, Nat.sub_add_cancel (sum_le hp ht)]
    have lead : (C (ι (Q ^ (d - ∑ j, t j) * (p.coeff t).comp (Polynomial.C ξ * Polynomial.X))) :
        MvPolynomial (Fin a) F) = C (ι Q) ^ (d - ∑ j, t j) * C (ι (ρ (p.coeff t))) := by
      rw [map_mul, map_pow, C_mul, C_pow]
      rfl
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), algebraMap_eq, lead, total]
    ring
  intro z
  rw [z, map_zero] at key
  have h1 : shift b (map (ι.comp ρ) p) = 0 :=
    (mul_eq_zero.mp key.symm).resolve_left fun h =>
      pow_ne_zero d q0 (C_injective _ _ (h.trans (map_zero C).symm))
  have h2 := back (map (ι.comp ρ) p)
  rw [h1, map_zero] at h2
  have inj : Function.Injective (ι.comp ρ) := hι.comp hρ
  exact p0 (map_injective _ inj (h2.symm.trans (map_zero _).symm))

/-- Translation is invertible over `K(z)`, so a nonzero polynomial stays nonzero. -/
theorem turned_ne {ξ : K} (hξ : ξ ≠ 0) (A : Fin a → Polynomial K) {Q : Polynomial K} (hQ : Q ≠ 0)
    {p : Common a} (hp : p.totalDegree ≤ d) (p0 : p ≠ 0) : turned d ξ A Q p ≠ 0 :=
  turned_ne_of_field (algebraMap (Polynomial K) (FractionRing (Polynomial K)))
    (IsFractionRing.injective (Polynomial K) _) hξ A hQ hp p0

/-- `p(z, y(z))` for a polynomial `p` over `K[z]` and a tuple `y` of power series. -/
def value {τ : Type} (y : τ → PowerSeries K) (p : MvPolynomial τ (Polynomial K)) : PowerSeries K :=
  eval₂ Polynomial.coeToPowerSeries.ringHom y p

theorem includeZ_eq :
    (Polynomial.aeval (R := K) (PowerSeries.X : PowerSeries K)).toRingHom =
      Polynomial.coeToPowerSeries.ringHom := by
  apply RingHom.ext
  intro q
  change Polynomial.aeval PowerSeries.X q = (q : PowerSeries K)
  rw [Polynomial.aeval_def]
  exact Polynomial.eval₂_C_X_eq_coe

theorem value_eq (y : Fin a → PowerSeries K) (p : Common a) :
    applyCommon PowerSeries.X y p = value y p := by
  change eval₂ (Polynomial.aeval (R := K) (PowerSeries.X : PowerSeries K)).toRingHom y p = _
  rw [includeZ_eq]
  rfl

theorem rescale_coe (ξ : K) (c : Polynomial K) :
    PowerSeries.rescale ξ (c : PowerSeries K) =
      ((c.comp (Polynomial.C ξ * Polynomial.X) : Polynomial K) : PowerSeries K) := by
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.comp_C_mul_X_coeff, mul_comm]

/-- `Q(z)^d p(ξ z, Y + A/Q)` at `Y = y(z)` is `Q(z)^d` times `p(z, y(z))` at `ξ z`. -/
theorem value_turned {ξ : K} {A : Fin a → Polynomial K} {Q : Polynomial K}
    {y : Fin a → PowerSeries K}
    (increment : ∀ j, (Q : PowerSeries K) * (PowerSeries.rescale ξ (y j) - y j) = A j)
    {p : Common a} (hp : p.totalDegree ≤ d) :
    value y (turned d ξ A Q p) = (Q : PowerSeries K) ^ d * PowerSeries.rescale ξ (value y p) := by
  have var (j) : value y (shiftVar A Q j) = Q * PowerSeries.rescale ξ (y j) := by
    rw [value, shiftVar, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
    change (Q : PowerSeries K) * y j + (A j : PowerSeries K) = _
    rw [← increment j]
    ring
  have hom : value y = eval₂Hom Polynomial.coeToPowerSeries.ringHom y := rfl
  have expand : value y p = ∑ t ∈ p.support, (p.coeff t : PowerSeries K) * ∏ j, y j ^ t j := by
    rw [value, eval₂_eq']
    rfl
  rw [expand, map_sum, Finset.mul_sum, turned, hom, map_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [map_mul, map_prod, eval₂Hom_C, map_mul (PowerSeries.rescale ξ), map_prod (PowerSeries.rescale ξ),
    rescale_coe]
  simp only [map_pow, ← hom, var, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change ((Q ^ (d - ∑ j, t j) * (p.coeff t).comp _ : Polynomial K) : PowerSeries K) * _ = _
  rw [Polynomial.coe_mul, Polynomial.coe_pow]
  have : (Q : PowerSeries K) ^ d = (Q : PowerSeries K) ^ (d - ∑ j, t j) * (Q : PowerSeries K) ^ ∑ j, t j := by
    rw [← pow_add, Nat.sub_add_cancel (sum_le hp ht)]
  rw [this]
  ring

/-- `P_i(z, Y, X_i) = Q_i(z)^d U(ξ_i z, Y + A_i(z)/Q_i(z), X_i)`, for `U` with coefficients in `K[z][Y]`. -/
def turnedBlock (d : ℕ) (ξ : K) (A : Fin a → Polynomial K) (Q : Polynomial K)
    (U : MvPolynomial (Fin r) (Common a)) : MvPolynomial (Fin r) (Common a) :=
  ∑ s ∈ U.support, monomial s (turned d ξ A Q (U.coeff s))

theorem coeff_turnedBlock (ξ : K) (A : Fin a → Polynomial K) (Q : Polynomial K)
    (U : MvPolynomial (Fin r) (Common a)) {s : Fin r →₀ ℕ} (hs : s ∈ U.support) :
    (turnedBlock d ξ A Q U).coeff s = turned d ξ A Q (U.coeff s) := by
  rw [turnedBlock, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' U.support s, ite_eq_left hs]

theorem support_turnedBlock {ξ : K} (hξ : ξ ≠ 0) (A : Fin a → Polynomial K) {Q : Polynomial K}
    (hQ : Q ≠ 0) {U : MvPolynomial (Fin r) (Common a)}
    (hU : ∀ s, (U.coeff s).totalDegree ≤ d) : (turnedBlock d ξ A Q U).support = U.support := by
  ext s
  by_cases hs : s ∈ U.support
  · refine iff_of_true ?_ hs
    rw [mem_support_iff, coeff_turnedBlock ξ A Q U hs]
    exact turned_ne hξ A hQ (hU s) (mem_support_iff.mp hs)
  · refine iff_of_false ?_ hs
    rw [mem_support_iff, not_not, turnedBlock, coeff_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq' U.support s, ite_eq_right hs]

theorem equation_turnedBlock {ξ : K} {A : Fin a → Polynomial K} {Q : Polynomial K}
    {y : Fin a → PowerSeries K} (x : Fin r → PowerSeries K)
    (increment : ∀ j, (Q : PowerSeries K) * (PowerSeries.rescale ξ (y j) - y j) = A j)
    {U : MvPolynomial (Fin r) (Common a)} (hU : ∀ s, (U.coeff s).totalDegree ≤ d) :
    equation PowerSeries.X y (fun j => PowerSeries.rescale ξ (x j)) (turnedBlock d ξ A Q U) =
      (Q : PowerSeries K) ^ d * PowerSeries.rescale ξ (equation PowerSeries.X y x U) := by
  have G : equation PowerSeries.X y x U = ∑ s ∈ U.support, value y (U.coeff s) * ∏ j, x j ^ s j := by
    conv_lhs => rw [U.as_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [equation, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
    exact congrArg (· * _) (value_eq y _)
  rw [G, map_sum, Finset.mul_sum, turnedBlock, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [equation, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  change applyCommon PowerSeries.X y _ * _ = _
  rw [value_eq, value_turned increment (hU s), map_mul, map_prod, mul_assoc]
  simp only [map_pow]

/-- Degrees of the turned equations. -/
theorem turned_degrees (ξ : Fin k → K) (nonzero : ∀ i, ξ i ≠ 0) (A : Fin k → Fin a → Polynomial K)
    (Q : Fin k → Polynomial K) (q0 : ∀ i, Q i ≠ 0) (degA : ∀ i j, (A i j).natDegree ≤ b₀)
    (degQ : ∀ i, (Q i).natDegree ≤ b₀) {U : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)}
    (positive : PositiveInX U) (bounded : Bounded h d U) :
    degrees (fun i => turnedBlock d (ξ i) (A i) (Q i) (split U)) (h + d * b₀) d := by
  have small (s) : ((split U).coeff s).totalDegree ≤ d := (split_good bounded s).1
  have supp (i) : (turnedBlock d (ξ i) (A i) (Q i) (split U)).support = (split U).support :=
    support_turnedBlock (nonzero i) (A i) (q0 i) small
  refine ⟨fun i => ?_, fun i s hs => ?_⟩
  · have total : (turnedBlock d (ξ i) (A i) (Q i) (split U)).totalDegree = (split U).totalDegree := by
      unfold totalDegree
      rw [supp i]
    rw [total]
    exact ⟨split_positive positive, split_degree bounded⟩
  · rw [supp i] at hs
    rw [coeff_turnedBlock _ _ _ _ hs]
    exact turned_good (degQ i) (degA i) (split_good bounded s)

/-- Order of the turned equation at `(z, y(z), x(ξ z))`. -/
theorem turned_order {ξ : K} (nonzero : ξ ≠ 0) {A : Fin a → Polynomial K} {Q : Polynomial K}
    {y : Fin a → PowerSeries K} (x : Fin r → PowerSeries K)
    (increment : ∀ j, (Q : PowerSeries K) * (PowerSeries.rescale ξ (y j) - y j) = A j)
    {U : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)} (bounded : Bounded h d U) :
    (value (Sum.elim y x) U).order ≤ (equation PowerSeries.X y (fun j => PowerSeries.rescale ξ (x j))
      (turnedBlock d ξ A Q (split U))).order := by
  have whole : equation PowerSeries.X y x (split U) = value (Sum.elim y x) U := by
    rw [equation_split, includeZ_eq]
    rfl
  rw [equation_turnedBlock x increment fun s => (split_good bounded s).1, PowerSeries.order_mul, whole,
    I6B.order_rotate _ nonzero]
  exact le_add_self

theorem value_rename {σ τ : Type} (e : σ → τ) (g : τ → PowerSeries K)
    (p : MvPolynomial σ (Polynomial K)) : value g (rename e p) = value (fun i => g (e i)) p :=
  eval₂_rename _ _ _ _

/-- The second factor as a polynomial in the differences `x_j(ξ_i z) - x_j(z)`. -/
theorem differences_eq (first : Fin k) (x : Fin r → PowerSeries K) (ξ : Fin k → K) (one : ξ first = 1)
    (B : Common (I6B.Elim.R k r)) :
    value (fun t : Differences r k first => PowerSeries.rescale (ξ t.2.val) (x t.1) - x t.1)
        (rename (splitIndex r first).symm B) =
      applyCommon PowerSeries.X (diff first fun i j => PowerSeries.rescale (ξ i) (x j)) B := by
  refine (value_rename _ _ B).trans ((congrArg (fun g => value g B) (funext fun t => ?_)).trans
    (value_eq (a := I6B.Elim.R k r) _ B).symm)
  change PowerSeries.rescale (ξ ((splitIndex r first).symm t).2.val) (x ((splitIndex r first).symm t).1) -
      x ((splitIndex r first).symm t).1 =
    PowerSeries.rescale (ξ ((splitIndex r first).symm t).2.val) (x ((splitIndex r first).symm t).1) -
      PowerSeries.rescale (ξ first) (x ((splitIndex r first).symm t).1)
  rw [one, PowerSeries.rescale_one]
  rfl

/-- **Lemma 5.10 (`rotatedelim`).** `ξ first = 1` is the printed `ξ_1 = 1`; the `ξ_i` need only be nonzero
(roots of unity are). The increments are written without division, `Q_i (y(ξ_i z) - y(z)) = A_i`. The
orders are in `ℕ∞`, so the case of infinite order is included. Uses: none. -/
theorem elimination_after_rotation (hr : 0 < r) (hk : k = 2 * (a + r)) (first : Fin k)
    (y : Fin a → PowerSeries K) (x : Fin r → PowerSeries K) (ξ : Fin k → K) (one : ξ first = 1)
    (nonzero : ∀ i, ξ i ≠ 0) (A : Fin k → Fin a → Polynomial K) (Q : Fin k → Polynomial K)
    (unit : ∀ i, (Q i).eval 0 ≠ 0)
    (increment : ∀ i j,
      (Q i : PowerSeries K) * (PowerSeries.rescale (ξ i) (y j) - y j) = A i j)
    (degA : ∀ i j, (A i j).natDegree ≤ b₀) (degQ : ∀ i, (Q i).natDegree ≤ b₀)
    (U : MvPolynomial (Fin a ⊕ Fin r) (Polynomial K)) (positive : PositiveInX U)
    (bounded : Bounded h d U) :
    let l := 2 * k * (r * (k - 1)) ^ 2 * d ^ 3
    ∃ (D : MvPolynomial (Fin a) (Polynomial K))
      (B : MvPolynomial (Differences r k first) (Polynomial K)),
      D ≠ 0 ∧ B ≠ 0 ∧ Bounded (k * l * (h + d * b₀)) (k * l * d) D ∧
      Bounded (k * l * (h + d * b₀)) (k * l * d) B ∧
      (value (Sum.elim y x) U).order ≤ (value y D).order +
        (value (fun t => PowerSeries.rescale (ξ t.2.val) (x t.1) - x t.1) B).order := by
  intro l
  have q0 (i) : Q i ≠ 0 := by
    rintro z
    exact unit i (by rw [z, Polynomial.eval_zero])
  have hd : 0 < d := (split_positive positive).trans_le (split_degree bounded)
  obtain ⟨D, B, D0, B0, hD, hB, le⟩ := split_order
    (fun i => turnedBlock d (ξ i) (A i) (Q i) (split U)) hr hk
    (turned_degrees ξ nonzero A Q q0 degA degQ positive bounded) first y
    (fun i j => PowerSeries.rescale (ξ i) (x j)) (value (Sum.elim y x) U).order
    (fun i => turned_order (nonzero i) x (increment i) bounded)
  refine ⟨D, rename (splitIndex r first).symm B, D0, fun h0 => B0 (rename_injective _
    (splitIndex r first).symm.injective (h0.trans (map_zero _).symm)), ⟨hD.1, hD.2⟩,
    bounded_rename _ ⟨hB.1.trans (length_le hk hr hd), hB.2⟩, ?_⟩
  have e1 := congrArg PowerSeries.order (value_eq y D)
  have e2 := congrArg PowerSeries.order (differences_eq first x ξ one B)
  exact le.trans (le_of_eq (congrArg₂ (· + ·) e1 e2.symm))

end CandidateI.Printed.Elimination
