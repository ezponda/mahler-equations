import AppendixA.Compare.Power

/-!
# Run 167 · Lemma A.2: orders along the lifted arc (mult.tex 148–157)

On the source of `u` the arc is `β(s) = (s, y(s^q))`, so `F(u(β)) = F(γ)(s^q)` (`aeval_arcS_pw`).
For `Q` in a component `U` of `u⁻¹V`, the product of the rotations `Q(ζ^i s, Y)` (`ζ` a primitive
`q`-th root of unity, `C` algebraically closed, `q ∈ C^×`) is `u^*(Q₀)` with `Q₀ ∈ I(V)`, and every
factor has the order of `Q(β)`. Hence `ord Q(β) ≥ μ(V)` (`mu_le_order`).
-/

noncomputable section

namespace A167

open MvPolynomial A152 A158 A160 A163

universe u

variable {E : Type u} [Field E] {t : ℕ}

/-- The arc `β(s) = (s, y(s^q))`. -/
def arcS (q : ℕ) (hq : q ≠ 0) (y : Fin t → PowerSeries E) : Option (Fin t) → PowerSeries E :=
  fun i => Option.elim i PowerSeries.X (fun j => PowerSeries.expand q hq (y j))

lemma aeval_arcS_pw (q : ℕ) (hq : q ≠ 0) (y : Fin t → PowerSeries E)
    (F : MvPolynomial (Option (Fin t)) E) :
    aeval (arcS q hq y) (pw q F) = PowerSeries.expand q hq (aeval (arcOf y) F) := by
  have h : (aeval (arcS q hq y)).comp (pw q) =
      (PowerSeries.expand q hq).comp (aeval (arcOf y)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    cases i <;> simp [arcS, arcOf, PowerSeries.expand_X]
  exact AlgHom.congr_fun h F

/-! ## Power series facts -/

lemma order_rescale {ω : E} (hω : ω ≠ 0) (f : PowerSeries E) :
    (PowerSeries.rescale ω f).order = f.order := by
  have key : ∀ (a : E), a ≠ 0 → ∀ g : PowerSeries E, g.order ≤ (PowerSeries.rescale a g).order := by
    intro a ha g
    refine PowerSeries.le_order _ _ fun i hi => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_of_lt_order i hi, mul_zero]
  refine le_antisymm ?_ (key ω hω f)
  have := key ω⁻¹ (inv_ne_zero hω) (PowerSeries.rescale ω f)
  rwa [PowerSeries.rescale_rescale, mul_inv_cancel₀ hω, PowerSeries.rescale_one,
    RingHom.id_apply] at this

lemma rescale_expand {q : ℕ} (hq : q ≠ 0) {ω : E} (hω : ω ^ q = 1) (f : PowerSeries E) :
    PowerSeries.rescale ω (PowerSeries.expand q hq f) = PowerSeries.expand q hq f := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [pow_mul, hω, one_pow, one_mul]
  · rw [mul_zero]

lemma nsmul_cancel {q : ℕ} (hq : q ≠ 0) {a b : ℕ∞} (h : q • a = q • b) : a = b := by
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe
  · rfl
  · rw [nsmul_eq_mul, nsmul_eq_mul, ENat.mul_top (by exact_mod_cast hq)] at h
    exact absurd h.symm (by exact_mod_cast ENat.natCast_ne_top _)
  · rw [nsmul_eq_mul, nsmul_eq_mul, ENat.mul_top (by exact_mod_cast hq)] at h
    exact absurd h (by exact_mod_cast ENat.natCast_ne_top _)
  · rename_i a b
    rw [nsmul_eq_mul, nsmul_eq_mul] at h
    have h' : q * a = q * b := by exact_mod_cast h
    exact_mod_cast Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h'

/-! ## Rotations `s ↦ ω s` -/

/-- `Q(s, Y) ↦ Q(ω s, Y)`. -/
def rot (ω : E) : MvPolynomial (Option (Fin t)) E →ₐ[E] MvPolynomial (Option (Fin t)) E :=
  aeval fun i => Option.elim i (C ω * X none) (fun j => X (some j))

lemma rot_rot (a b : E) (Q : MvPolynomial (Option (Fin t)) E) :
    rot a (rot b Q) = rot (a * b) Q := by
  have h : (rot a).comp (rot b) = (rot (t := t) (a * b)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    cases i
    · simp only [rot, AlgHom.comp_apply, aeval_X, Option.elim, map_mul, aeval_C,
        algebraMap_eq, C_mul]
      ring
    · simp [rot]
  exact AlgHom.congr_fun h Q

lemma rot_one (Q : MvPolynomial (Option (Fin t)) E) : rot 1 Q = Q := by
  have h : rot (t := t) (1 : E) = AlgHom.id E _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    cases i <;> simp [rot]
  rw [h]; rfl

lemma monomial_split (e : Option (Fin t) →₀ ℕ) (c : E) :
    monomial e c = C c * (X none ^ e none * ∏ j : Fin t, X (some j) ^ e (some j)) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]

lemma rot_monomial (ω : E) (e : Option (Fin t) →₀ ℕ) (c : E) :
    rot ω (monomial e c) = monomial e (ω ^ e none * c) := by
  rw [monomial_split, monomial_split]
  simp only [rot, map_mul, map_pow, map_prod, aeval_X, aeval_C, algebraMap_eq, Option.elim,
    C_mul, C_pow]
  ring

lemma coeff_rot (ω : E) (Q : MvPolynomial (Option (Fin t)) E) (e : Option (Fin t) →₀ ℕ) :
    (rot ω Q).coeff e = ω ^ e none * Q.coeff e := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d c =>
    classical
    simp only [MvPolynomial.coeff, rot_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p r hp hr =>
    simp only [MvPolynomial.coeff] at hp hr ⊢
    simp [hp, hr, mul_add]

lemma dvd_of_rot_eq {q : ℕ} {ζ : E} (hζ : IsPrimitiveRoot ζ q)
    {P : MvPolynomial (Option (Fin t)) E} (h : rot ζ P = P) {e : Option (Fin t) →₀ ℕ}
    (he : P.coeff e ≠ 0) : q ∣ e none := by
  have h1 := congrArg (MvPolynomial.coeff e) h
  rw [coeff_rot] at h1
  have h2 : ζ ^ e none = 1 := mul_right_cancel₀ he (h1.trans (one_mul _).symm)
  exact (hζ.pow_eq_one_iff_dvd _).mp h2

lemma exists_pw_of_dvd {q : ℕ} (hq : 0 < q) (P : MvPolynomial (Option (Fin t)) E)
    (h : ∀ e ∈ P.support, q ∣ e none) : ∃ Q₀, pw q Q₀ = P := by
  classical
  refine ⟨∑ e ∈ P.support, monomial (Finsupp.update e none (e none / q)) (P.coeff e), ?_⟩
  conv_rhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [monomial_split, monomial_split]
  simp only [map_mul, map_pow, map_prod, pw_C, pw_X_none, pw_X_some, Finsupp.update_apply,
    ite_true, reduceCtorEq, ite_false]
  rw [← pow_mul, Nat.mul_div_cancel' (h e he)]

/-- `aeval β (Q(ω s, Y)) = rescale ω (aeval β Q)` when `ω^q = 1`. -/
lemma aeval_arcS_rot {q : ℕ} (hq : q ≠ 0) (y : Fin t → PowerSeries E) {ω : E} (hω : ω ^ q = 1)
    (Q : MvPolynomial (Option (Fin t)) E) :
    aeval (arcS q hq y) (rot ω Q) = PowerSeries.rescale ω (aeval (arcS q hq y) Q) := by
  have h : (aeval (arcS q hq y)).toRingHom.comp (rot ω).toRingHom =
      (PowerSeries.rescale ω).comp (aeval (arcS q hq y)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · ext n
      simp only [PowerSeries.coeff_rescale, rot, AlgHom.toRingHom_eq_coe,
        RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, aeval_C, algebraMap_eq,
        PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        PowerSeries.coeff_C]
      split_ifs with h <;> simp [h]
    · cases i
      · simp [rot, arcS, PowerSeries.rescale_X]
      · simp [rot, arcS, rescale_expand hq hω]
  exact RingHom.congr_fun h Q

/-- mult.tex 148–157: `ord Q(β) ≥ μ(V)` for `Q` in a component of `u⁻¹V`. -/
theorem mu_le_order [IsAlgClosed E] {q : ℕ} (hq0 : 0 < q) (hq : (q : E) ≠ 0)
    (y : Fin t → PowerSeries E) {V : Ideal (MvPolynomial (Option (Fin t)) E)} [V.IsPrime]
    (hx : X none ∉ V) {U : Ideal (MvPolynomial (Option (Fin t)) E)}
    (hU : U ∈ (Ideal.map (pw q) V).minimalPrimes) {Q : MvPolynomial (Option (Fin t)) E}
    (hQ : Q ∈ U) : mu (arcOf y) V ≤ (aeval (arcS q hq0.ne' y) Q).order := by
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have : NeZero (q : E) := ⟨hq⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E q
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  set f : ℕ → MvPolynomial (Option (Fin t)) E := fun i => rot (ζ ^ i) Q with hf
  set P := ∏ i ∈ Finset.range (q' + 1), f i with hP
  have hf0 : f 0 = Q := by simp [hf, rot_one]
  have hfq : f (q' + 1) = f 0 := by simp only [hf, hζ.pow_eq_one, pow_zero]
  have hinv : rot ζ P = P := by
    have h1 : rot ζ P = ∏ i ∈ Finset.range (q' + 1), f (i + 1) := by
      rw [hP, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hf, rot_rot, pow_succ']
    have h2 := Finset.prod_range_succ f (q' + 1)
    have h3 := Finset.prod_range_succ' f (q' + 1)
    rw [hfq] at h2
    rw [h1]
    refine mul_right_cancel₀ (b := f 0) (by rw [hf0]; exact hQ0) ?_
    rw [← h3, h2]
  obtain ⟨Q₀, hQ₀⟩ := exists_pw_of_dvd hq0 P fun e he =>
    dvd_of_rot_eq hζ hinv (mem_support_iff.mp he)
  have hPU : P ∈ U := by
    rw [hP, Finset.prod_range_succ', hf0]
    exact Ideal.mul_mem_left _ _ hQ
  have hQ₀V : Q₀ ∈ V := by
    rw [← comap_pw hq0 hq hx hU, Ideal.mem_comap, hQ₀]; exact hPU
  have hord : ∀ i, (aeval (arcS (q' + 1) hq0.ne' y) (f i)).order =
      (aeval (arcS (q' + 1) hq0.ne' y) Q).order := by
    intro i
    have hω : (ζ ^ i) ^ (q' + 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hf, aeval_arcS_rot _ y hω, order_rescale (pow_ne_zero _ (hζ.ne_zero (by omega)))]
  have h1 : (aeval (arcS (q' + 1) hq0.ne' y) P).order =
      (q' + 1) • (aeval (arcOf y) Q₀).order := by
    rw [← hQ₀, aeval_arcS_pw, PowerSeries.order_expand]
  have h2 : (aeval (arcS (q' + 1) hq0.ne' y) P).order =
      (q' + 1) • (aeval (arcS (q' + 1) hq0.ne' y) Q).order := by
    rw [hP, map_prod, PowerSeries.order_prod, Finset.sum_congr rfl fun i _ => hord i,
      Finset.sum_const, Finset.card_range]
  have h3 := nsmul_cancel hq0.ne' (h1.symm.trans h2)
  rw [← h3]
  exact mu_le_nu (arcOf y) hQ₀V

end A167
