import ArticleOne.I4BaseOperators
import Exact.Increment

/-!
# The zero-slope step of the one-step lemma (Article I, Section 5)

The proof of the one-step principle `onestepfixed` of Article I ends, at slope zero,
with the following argument. Suppose that for a primitive `N`-th root of unity
`ξ` (in the paper `N = p^n`) there are polynomials `a ≠ 0`, `a_i` (not all zero)
and `b` of degree at most `h < N` such that, with `A_i = a_i/a`, `c = b/a`,

* `g₀A_i = A_i` (invariance of the coefficients of the derivatives), and
* `Σ_i A_i Δ_ξ f_{*,i} = c - g₀c`, multiplied by `a·g₀a`.

Then the `A_i` are constants (`const_of_rescale`), `U = c + Σ A_i f_{*,i}` is an
invariant series regular at `0` (`factor_of_rescale`), `U` is not constant by
independence of the classes (`rational_of_mul`), so `ord₀(U - U(0)) ≥ N`
(`low_of_invariant`); `Δ(V)` keeps the first term of `U - U(0)` (`applyOp_first`)
and makes it rational of degree `O(h+1)` (`RatDeg`, `ratDeg_applyOp`); a nonzero
rational function of degree `≤ d` has a nonzero coefficient of index `≤ d`
(`RatDeg.exists_coeff`). Hence `N ≤ C(h+1)`: this is `zeroSlope`, with the
constant `C` depending only on the list and on `Δ`. `zeroSlope_rot` states it
for the rotations `Rot p` and the increments of the historical development.

The statements use only formal power series over `K` (no place). They follow
the printed paragraph "At slope zero ..." of the proof of `onestepfixed`.
-/

set_option autoImplicit false
open ArticleI Finset
open scoped Classical

namespace CandidateI.ZeroSlope
noncomputable section

local notation "Pol" => Polynomial K

/-! ### Rational functions of bounded degree -/

/-- `G = P/M` with `M ≠ 0` and `deg M, deg P ≤ d`. -/
def RatDeg (d : ℕ) (G : Series) : Prop :=
  ∃ M P : Pol, M ≠ 0 ∧ M.natDegree ≤ d ∧ P.natDegree ≤ d ∧ (M : Series) * G = P

theorem RatDeg.mono {d d' : ℕ} (le : d ≤ d') {G : Series} (h : RatDeg d G) : RatDeg d' G := by
  obtain ⟨M, P, hM, dM, dP, e⟩ := h
  exact ⟨M, P, hM, dM.trans le, dP.trans le, e⟩

theorem RatDeg.add {d₁ d₂ : ℕ} {G₁ G₂ : Series} (h₁ : RatDeg d₁ G₁) (h₂ : RatDeg d₂ G₂) :
    RatDeg (d₁ + d₂) (G₁ + G₂) := by
  obtain ⟨M₁, P₁, hM₁, dM₁, dP₁, e₁⟩ := h₁
  obtain ⟨M₂, P₂, hM₂, dM₂, dP₂, e₂⟩ := h₂
  refine ⟨M₁ * M₂, M₂ * P₁ + M₁ * P₂, mul_ne_zero hM₁ hM₂, ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_mul_le.trans (add_le_add dM₁ dM₂)
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
  · rw [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, ← e₁, ← e₂]
    ring

theorem RatDeg.smul {d : ℕ} {G : Series} (h : RatDeg d G) (c : K) : RatDeg d (c • G) := by
  obtain ⟨M, P, hM, dM, dP, e⟩ := h
  refine ⟨M, Polynomial.C c * P, hM, dM, (Polynomial.natDegree_C_mul_le _ _).trans dP, ?_⟩
  rw [PowerSeries.smul_eq_C_mul, Polynomial.coe_mul, Polynomial.coe_C, ← e]
  ring

theorem RatDeg.const (x : K) : RatDeg 0 (PowerSeries.C x) :=
  ⟨1, Polynomial.C x, one_ne_zero, by simp, by simp, by simp⟩

theorem RatDeg.zero : RatDeg 0 (0 : Series) :=
  ⟨1, 0, one_ne_zero, by simp, by simp, by simp⟩

theorem RatDeg.sub {d₁ d₂ : ℕ} {G₁ G₂ : Series} (h₁ : RatDeg d₁ G₁) (h₂ : RatDeg d₂ G₂) :
    RatDeg (d₁ + d₂) (G₁ - G₂) := by
  have e : G₁ - G₂ = G₁ + (-1 : K) • G₂ := by
    rw [neg_one_smul, sub_eq_add_neg]
  rw [e]
  exact h₁.add (h₂.smul (-1))

theorem V_coe {s : ℕ} (hs : 0 < s) (M : Pol) :
    V s (M : Series) = (Polynomial.expand K s M : Series) := by
  ext n
  simp only [V, PowerSeries.coeff_mk, Polynomial.coeff_coe, Polynomial.coeff_expand hs]

theorem RatDeg.dilate {d s : ℕ} (hs : 0 < s) {G : Series} (h : RatDeg d G) :
    RatDeg (s * d) (V s G) := by
  obtain ⟨M, P, hM, dM, dP, e⟩ := h
  refine ⟨Polynomial.expand K s M, Polynomial.expand K s P, ?_, ?_, ?_, ?_⟩
  · exact (Polynomial.expand_ne_zero hs).mpr hM
  · rw [Polynomial.natDegree_expand]; exact by rw [mul_comm]; exact Nat.mul_le_mul_left s dM
  · rw [Polynomial.natDegree_expand]; exact by rw [mul_comm]; exact Nat.mul_le_mul_left s dP
  · rw [← V_coe hs, ← V_coe hs, Vexpand hs.ne', Vexpand hs.ne', Vexpand hs.ne', ← map_mul, e]

theorem RatDeg.sum {β : Type} (t : Finset β) (d : β → ℕ) (G : β → Series)
    (h : ∀ b ∈ t, RatDeg (d b) (G b)) : RatDeg (∑ b ∈ t, d b) (∑ b ∈ t, G b) := by
  induction t using Finset.induction_on with
  | empty => simpa using RatDeg.zero
  | insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (h x (mem_insert_self x t)).add (ih fun b hb => h b (mem_insert_of_mem hb))

theorem RatDeg.applyOp {S : Alphabet} (hs : PrimeSet S) (Δ : MvPolynomial S K) {d : ℕ}
    {G : Series} (h : RatDeg d G) :
    RatDeg ((∑ e ∈ Δ.support, index S e) * d) (ArticleI.applyOp S Δ G) := by
  rw [Finset.sum_mul]
  exact RatDeg.sum _ _ _ fun e _ => (h.dilate (indexPos hs e)).smul _

theorem ratDeg_of_rational {G : Series} (h : G ∈ rational) : ∃ d, RatDeg d G := by
  obtain ⟨N, D, h0, e⟩ := h
  have hD : D ≠ 0 := fun z => h0 (by rw [z, Polynomial.eval_zero])
  exact ⟨max D.natDegree N.natDegree, D, N, hD, le_max_left _ _, le_max_right _ _, e⟩

/-- A nonzero rational function of degree at most `d` has a nonzero coefficient of
index at most `d`, i.e. order at most `d`. -/
theorem RatDeg.exists_coeff {d : ℕ} {G : Series} (h : RatDeg d G) (hG : G ≠ 0) :
    ∃ j ≤ d, PowerSeries.coeff j G ≠ 0 := by
  obtain ⟨M, P, hM, -, dP, e⟩ := h
  by_contra hne
  push Not at hne
  have dvd : (PowerSeries.X : Series) ^ (d + 1) ∣ G :=
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => hne m (by omega)
  have dvdP : (PowerSeries.X : Series) ^ (d + 1) ∣ (P : Series) := e ▸ dvd_mul_of_dvd_right dvd _
  have P0 : P = 0 := by
    refine Polynomial.ext fun m => ?_
    rw [Polynomial.coeff_zero]
    by_cases hm : m ≤ d
    · have := PowerSeries.X_pow_dvd_iff.mp dvdP m (by omega)
      rwa [Polynomial.coeff_coe] at this
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (p := P) (n := m) (by omega)
  rw [P0, Polynomial.coe_zero] at e
  have hM' : (M : Series) ≠ 0 := fun z => hM (Polynomial.coe_eq_zero_iff.mp z)
  exact hG ((mul_eq_zero.mp e).resolve_left hM')

/-! ### Invariant series -/

variable {ξ : K} {N : ℕ}

/-- An invariant series has no exponents strictly between `0` and `N`. -/
theorem low_of_invariant (prim : IsPrimitiveRoot ξ N) {U : Series}
    (hU : PowerSeries.rescale ξ U = U) {j : ℕ} (j0 : j ≠ 0) (jN : j < N) :
    PowerSeries.coeff j U = 0 := by
  have h := congrArg (PowerSeries.coeff j) hU
  rw [PowerSeries.coeff_rescale] at h
  have ne : ξ ^ j - 1 ≠ 0 := sub_ne_zero.mpr (prim.pow_ne_one_of_pos_of_lt j0 jN)
  have : (ξ ^ j - 1) * PowerSeries.coeff j U = 0 := by rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp this).resolve_left ne

/-- Splitting `a = X^k q` with `q(0) ≠ 0`, `k ≤ deg a`. -/
theorem split (a : Pol) (ha : a ≠ 0) :
    ∃ (k : ℕ) (q : Pol), k ≤ a.natDegree ∧ q.coeff 0 ≠ 0 ∧ a = Polynomial.X ^ k * q := by
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd a ha 0
  rw [map_zero, sub_zero] at hq hnd
  have q0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact ha hq
  refine ⟨a.rootMultiplicity 0, q, ?_, fun z => hnd (Polynomial.X_dvd_iff.mpr z), hq⟩
  have := congrArg Polynomial.natDegree hq
  rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) q0,
    Polynomial.natDegree_X_pow] at this
  omega

/-- **Regularity of an invariant quotient.** If `W/a` is invariant under `z ↦ ξz`,
with `a ≠ 0` of degree `< N`, then `W = a U` for an invariant series `U` (the
quotient has no pole at `0`). -/
theorem factor_of_rescale (prim : IsPrimitiveRoot ξ N) {h : ℕ} (hN : h < N) {a : Pol}
    (ha : a ≠ 0) (da : a.natDegree ≤ h) {W : Series}
    (eq : (a : Series) * PowerSeries.rescale ξ W = PowerSeries.rescale ξ (a : Series) * W) :
    ∃ U : Series, W = (a : Series) * U ∧ PowerSeries.rescale ξ U = U := by
  have ξ0 : ξ ≠ 0 := prim.ne_zero (by omega)
  obtain ⟨k, q, hk, q0, rfl⟩ := split a ha
  have kN : k < N := by omega
  set Q : Series := (q : Series)
  have cQ : PowerSeries.constantCoeff Q ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]; exact q0
  have Qne : Q ≠ 0 := fun z => cQ (by rw [z, map_zero])
  have cQ' : PowerSeries.constantCoeff (PowerSeries.rescale ξ Q) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact cQ
  have Q'ne : PowerSeries.rescale ξ Q ≠ 0 := fun z => cQ' (by rw [z, map_zero])
  have Xk : (PowerSeries.X : Series) ^ k ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  have Cne : PowerSeries.C (ξ ^ k) ≠ 0 := fun z => pow_ne_zero k ξ0
    (by simpa using congrArg PowerSeries.constantCoeff z)
  have coeA : ((Polynomial.X ^ k * q : Pol) : Series) = PowerSeries.X ^ k * Q := by
    rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
  have rX : PowerSeries.rescale ξ ((PowerSeries.X : Series) ^ k) =
      PowerSeries.C (ξ ^ k) * PowerSeries.X ^ k := by
    rw [map_pow, PowerSeries.rescale_X, mul_pow, map_pow]
  rw [coeA] at eq ⊢
  have e1 : Q * PowerSeries.rescale ξ W = PowerSeries.C (ξ ^ k) * PowerSeries.rescale ξ Q * W := by
    apply mul_left_cancel₀ Xk
    rw [map_mul, rX] at eq
    linear_combination eq
  obtain ⟨U', rfl⟩ : ∃ U', W = Q * U' :=
    ⟨Q⁻¹ * W, by rw [← mul_assoc, PowerSeries.mul_inv_cancel Q cQ, one_mul]⟩
  have e2 : PowerSeries.rescale ξ U' = PowerSeries.C (ξ ^ k) * U' := by
    apply mul_left_cancel₀ (mul_ne_zero Qne Q'ne)
    rw [map_mul] at e1
    linear_combination e1
  have low : ∀ m < k, PowerSeries.coeff m U' = 0 := by
    intro m hm
    have h2 := congrArg (PowerSeries.coeff m) e2
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul] at h2
    have ne : ξ ^ m ≠ ξ ^ k := by
      intro e
      have h3 : ξ ^ m * ξ ^ (k - m) = ξ ^ m * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hm.le, mul_one, e]
      exact prim.pow_ne_one_of_pos_of_lt (by omega) (by omega)
        (mul_left_cancel₀ (pow_ne_zero _ ξ0) h3)
    have h4 : (ξ ^ m - ξ ^ k) * PowerSeries.coeff m U' = 0 := by rw [sub_mul, h2, sub_self]
    exact (mul_eq_zero.mp h4).resolve_left (sub_ne_zero.mpr ne)
  obtain ⟨U, rfl⟩ := PowerSeries.X_pow_dvd_iff.mpr low
  refine ⟨U, by ring, ?_⟩
  rw [map_mul, rX] at e2
  apply mul_left_cancel₀ (mul_ne_zero Cne Xk)
  linear_combination e2

/-- **Invariant rational functions of small degree are constant.** If `u/a` is
invariant under `z ↦ ξz` with `ξ` a primitive `N`-th root of unity and
`deg a, deg u ≤ h < N`, then `u = c a`. -/
theorem const_of_rescale (prim : IsPrimitiveRoot ξ N) {h : ℕ} (hN : h < N) {a u : Pol}
    (ha : a ≠ 0) (da : a.natDegree ≤ h) (du : u.natDegree ≤ h)
    (e : (a : Series) * PowerSeries.rescale ξ (u : Series) =
      PowerSeries.rescale ξ (a : Series) * u) :
    ∃ c : K, u = Polynomial.C c * a := by
  obtain ⟨U, hu, hU⟩ := factor_of_rescale prim hN ha da e
  refine ⟨PowerSeries.constantCoeff U, ?_⟩
  set u0 := PowerSeries.constantCoeff U
  by_contra hne
  have g0 : U - PowerSeries.C u0 ≠ 0 := by
    intro z
    apply hne
    apply Polynomial.coe_inj.mp
    rw [hu, sub_eq_zero.mp z, Polynomial.coe_mul, Polynomial.coe_C, mul_comm]
  have rd : RatDeg h (U - PowerSeries.C u0) := by
    refine ⟨a, u - Polynomial.C u0 * a, ha, da, ?_, ?_⟩
    · exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le du ((Polynomial.natDegree_C_mul_le _ _).trans da))
    · rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, hu]
      ring
  obtain ⟨j, hj, hne'⟩ := rd.exists_coeff g0
  apply hne'
  by_cases j0 : j = 0
  · subst j0
    simp [u0]
  · rw [map_sub, low_of_invariant prim hU j0 (by omega), PowerSeries.coeff_C]
    simp [j0]

/-- A series `F` with `a F` a polynomial, `a ≠ 0`, is rational (also when
`a(0) = 0`). -/
theorem rational_of_mul {a P : Pol} (ha : a ≠ 0) {F : Series} (e : (a : Series) * F = P) :
    F ∈ rational := by
  obtain ⟨k, q, -, q0, rfl⟩ := split a ha
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at e
  have dvd : (PowerSeries.X : Series) ^ k ∣ (P : Series) := ⟨(q : Series) * F, by rw [← e]; ring⟩
  have dvdP : Polynomial.X ^ k ∣ P := Polynomial.X_pow_dvd_iff.mpr fun m hm => by
    have := PowerSeries.X_pow_dvd_iff.mp dvd m hm
    rwa [Polynomial.coeff_coe] at this
  obtain ⟨P', rfl⟩ := dvdP
  refine ⟨P', q, by rwa [← Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero k PowerSeries.X_ne_zero : (PowerSeries.X : Series) ^ k ≠ 0)
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X] at e
  linear_combination e

/-- **`Δ(V)` keeps the first term.** If `g` has no coefficients below `m ≥ 1`
and `Δ(0) = 1`, then `Δ(V) g` and `g` agree up to index `m`: every dilation
other than the identity raises the order. -/
theorem applyOp_first {S : Alphabet} (hs : PrimeSet S) (Δ : MvPolynomial S K)
    (hΔ : MvPolynomial.constantCoeff Δ = 1) {g : Series} {m : ℕ}
    (low : ∀ i < m, PowerSeries.coeff i g = 0) (m0 : 0 < m) :
    ∀ j ≤ m, PowerSeries.coeff j (applyOp S Δ g) = PowerSeries.coeff j g := by
  intro j hj
  rw [applyOp, map_sum, Finset.sum_eq_single 0]
  · rw [map_smul, smul_eq_mul, ← MvPolynomial.constantCoeff_eq, hΔ, one_mul]
    simp [index, Vone]
  · intro e _ e0
    have d1 : index S e ≠ 1 := fun h1 => e0 (indexInj hs (h1.trans (by simp [index])))
    have d2 : 1 < index S e := by have := indexPos hs e; omega
    rw [map_smul, smul_eq_mul, V, PowerSeries.coeff_mk]
    split_ifs with hd
    · rw [low _ ?_, mul_zero]
      by_cases j0 : j = 0
      · subst j0; simpa using m0
      · exact (Nat.div_lt_self (Nat.pos_of_ne_zero j0) d2).trans_le hj
    · rw [mul_zero]
  · intro h0
    rw [MvPolynomial.notMem_support_iff.mp h0, zero_smul, map_zero]

theorem rescale_C (x : K) : PowerSeries.rescale ξ (PowerSeries.C x) = PowerSeries.C x := by
  ext n
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, hn]

/-- **The zero-slope step of the one-step principle.** For a list `f` of series
whose classes modulo `K(z)` are independent and a polynomial `Δ`, `Δ(0) = 1`, with
every `Δ(V) f_i` rational, there is `C` such that no identity of the printed form
exists at a primitive `N`-th root of unity `ξ` with `C(h+1) < N`: polynomials
`a ≠ 0`, `a_i` not all zero, `b` of degree `≤ h` with `a_i/a` invariant and
`Σ_i a_i (g₀a) Δ_ξ f_i = b (g₀a) - a (g₀b)`. -/
theorem zeroSlope {S : Alphabet} (hs : PrimeSet S) {ι : Type} [Fintype ι] (f : ι → Series)
    (li : LinearIndependent K (cl ∘ f)) (Δ : MvPolynomial S K)
    (hΔ : MvPolynomial.constantCoeff Δ = 1) (rat : ∀ i, applyOp S Δ (f i) ∈ rational) :
    ∃ C : ℕ, 0 < C ∧ ∀ (ξ : K) (N h : ℕ), IsPrimitiveRoot ξ N → C * (h + 1) < N →
      ∀ (A : ι → Pol) (a b : Pol), a ≠ 0 → (∃ i, A i ≠ 0) → a.natDegree ≤ h →
      b.natDegree ≤ h → (∀ i, (A i).natDegree ≤ h) →
      (∀ i, PowerSeries.rescale ξ (A i : Series) * a =
        (A i : Series) * PowerSeries.rescale ξ (a : Series)) →
      ∑ i, (A i : Series) * PowerSeries.rescale ξ (a : Series) *
          (PowerSeries.rescale ξ (f i) - f i) =
        (b : Series) * PowerSeries.rescale ξ (a : Series) - a * PowerSeries.rescale ξ (b : Series) →
      False := by
  choose d hd using fun i => ratDeg_of_rational (rat i)
  set σ := ∑ e ∈ Δ.support, index S e
  refine ⟨σ + ∑ i, d i + 1, by omega, ?_⟩
  intro ξ N h prim hC A a b ha hA da db dA inv eqn
  have hle : h + 1 ≤ (σ + ∑ i, d i + 1) * (h + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hN : h < N := lt_of_lt_of_le (Nat.lt_succ_self h) (hle.trans hC.le)
  -- the coefficients are constants
  have hconst : ∀ i, ∃ c : K, A i = Polynomial.C c * a := fun i =>
    const_of_rescale prim hN ha da (dA i) (by rw [mul_comm, inv i, mul_comm])
  choose c hc using hconst
  have cne : ∃ i, c i ≠ 0 := by
    obtain ⟨i, hi⟩ := hA
    exact ⟨i, fun z => hi (by rw [hc i, z, map_zero, zero_mul])⟩
  set F : Series := ∑ i, c i • f i with hF
  set aS : Series := (a : Series)
  set bS : Series := (b : Series)
  have e : ∑ i, (A i : Series) * PowerSeries.rescale ξ aS * (PowerSeries.rescale ξ (f i) - f i) =
      aS * PowerSeries.rescale ξ aS * (PowerSeries.rescale ξ F - F) := by
    calc _ = ∑ i, aS * PowerSeries.rescale ξ aS *
            (PowerSeries.C (c i) * PowerSeries.rescale ξ (f i) - PowerSeries.C (c i) * f i) :=
          Finset.sum_congr rfl fun i _ => by
            rw [hc i, Polynomial.coe_mul, Polynomial.coe_C]
            ring
      _ = aS * PowerSeries.rescale ξ aS * (PowerSeries.rescale ξ F - F) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, hF, map_sum]
          simp only [PowerSeries.smul_eq_C_mul, map_mul, rescale_C]
  -- `W = aF + b` is `a` times an invariant series
  have eF : aS * PowerSeries.rescale ξ (aS * F + bS) =
      PowerSeries.rescale ξ aS * (aS * F + bS) := by
    rw [map_add, map_mul]
    linear_combination (e.symm.trans eqn)
  obtain ⟨U, hWU, hU⟩ := factor_of_rescale prim hN ha da eF
  set u0 := PowerSeries.constantCoeff U
  set g0 := U - PowerSeries.C u0 with hg0
  have lowg : ∀ j < N, PowerSeries.coeff j g0 = 0 := by
    intro j hj
    by_cases j0 : j = 0
    · subst j0
      simp [g0, u0]
    · rw [map_sub, low_of_invariant prim hU j0 hj, PowerSeries.coeff_C]
      simp [j0]
  -- `U` is not constant: otherwise `Σ c_i f_i` would be rational
  have g0ne : g0 ≠ 0 := by
    intro z
    have hUc : U = PowerSeries.C u0 := sub_eq_zero.mp z
    have e' : aS * F = ((Polynomial.C u0 * a - b : Pol) : Series) := by
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C]
      rw [hUc] at hWU
      linear_combination hWU
    have hr := rational_of_mul ha e'
    obtain ⟨i, hi⟩ := cne
    apply hi
    have z' : cl F = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr hr
    rw [hF, map_sum] at z'
    exact (Fintype.linearIndependent_iff.mp li) c
      (by simpa only [map_smul, Function.comp_apply] using z') i
  -- the first nonzero coefficient of `U - U(0)` has index at least `N`
  have ex : ∃ j, PowerSeries.coeff j g0 ≠ 0 := by
    by_contra hne
    push Not at hne
    exact g0ne (PowerSeries.ext fun j => by simpa using hne j)
  have hm : PowerSeries.coeff (Nat.find ex) g0 ≠ 0 := Nat.find_spec ex
  have below : ∀ i < Nat.find ex, PowerSeries.coeff i g0 = 0 := fun i hi => by
    have := Nat.find_min ex hi
    push Not at this
    exact this
  have Nm : N ≤ Nat.find ex := by
    by_contra hlt
    push Not at hlt
    exact hm (lowg _ hlt)
  have m0 : 0 < Nat.find ex := by omega
  have first := applyOp_first hs Δ hΔ below m0
  -- `Δ(V)(U - U(0))` is rational of degree `≤ Σ d_i + σ h`
  have rd : RatDeg (∑ i, d i + σ * h + σ * 0) (applyOp S Δ g0) := by
    obtain ⟨L, hL⟩ := opLinear hs Δ
    have hg : g0 = ∑ i, c i • f i + (U - F) - PowerSeries.C u0 := by
      rw [hg0, hF]
      ring
    have split : applyOp S Δ g0 = ∑ i, c i • applyOp S Δ (f i) + applyOp S Δ (U - F) -
        applyOp S Δ (PowerSeries.C u0) := by
      rw [hg]
      simp only [← hL]
      rw [map_sub, map_add, map_sum]
      simp only [map_smul]
    rw [split]
    have hG : RatDeg h (U - F) := ⟨a, b, ha, da, db, by linear_combination -hWU⟩
    exact ((RatDeg.sum _ _ _ fun i _ => (hd i).smul (c i)).add (hG.applyOp hs Δ)).sub
      ((RatDeg.const u0).applyOp hs Δ)
  obtain ⟨j, hj, hjne⟩ := rd.exists_coeff (by
    intro z
    apply hm
    rw [← first _ le_rfl, z, map_zero])
  have jm : Nat.find ex ≤ j := by
    by_contra hlt
    push Not at hlt
    exact hjne (by rw [first j hlt.le]; exact below j hlt)
  have bound : ∑ i, d i + σ * h + σ * 0 ≤ (σ + ∑ i, d i + 1) * (h + 1) := by
    generalize ∑ i, d i = D
    rw [mul_zero, add_zero, Nat.add_mul, Nat.add_mul, Nat.mul_succ, Nat.mul_succ]
    omega
  exact lt_irrefl N (lt_of_le_of_lt (Nm.trans (jm.trans (hj.trans bound))) hC)

/-- `zeroSlope` for the rotations `g ∈ Rot p` and the increments
`Δ_g f = g f - f` of the historical development (`ArticleI.rotate`,
`ArticleI.increment`), with `ξ = rootVal p g` of order `p^n`. -/
theorem zeroSlope_rot {S : Alphabet} (hs : PrimeSet S) {ι : Type} [Fintype ι] (f : ι → Series)
    (li : LinearIndependent K (cl ∘ f)) (Δ : MvPolynomial S K)
    (hΔ : MvPolynomial.constantCoeff Δ = 1) (rat : ∀ i, applyOp S Δ (f i) ∈ rational) :
    ∃ C : ℕ, 0 < C ∧ ∀ (p n h : ℕ) (g : Rot p), IsPrimitiveRoot (rootVal p g) (p ^ n) →
      C * (h + 1) < p ^ n →
      ∀ (A : ι → Pol) (a b : Pol), a ≠ 0 → (∃ i, A i ≠ 0) → a.natDegree ≤ h →
      b.natDegree ≤ h → (∀ i, (A i).natDegree ≤ h) →
      (∀ i, rotate g (A i : Series) * a = (A i : Series) * rotate g (a : Series)) →
      ∑ i, (A i : Series) * rotate g (a : Series) * increment (f i) g =
        (b : Series) * rotate g (a : Series) - a * rotate g (b : Series) →
      False := by
  obtain ⟨C, C0, hC⟩ := zeroSlope hs f li Δ hΔ rat
  exact ⟨C, C0, fun p n h g prim lt A a b => hC (rootVal p g) (p ^ n) h prim lt A a b⟩

end
end CandidateI.ZeroSlope
