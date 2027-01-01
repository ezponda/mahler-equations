import CandidateII.Mixed.Dirichlet
import MixedChain

/-!
# The constant equations and the resolvent tower (Article II, Theorem 5.6)

`ConstEq l q` is one constant equation of `consequences.tex`
(`T = a + b V_ℓ + ℓ Σ_{d ∈ I} c_d V_d`, `W = Θ_{0,1} + V_q T W`, `W(0) = 0`)
with the printed hypotheses. `W q T` is its normalized solution, `U q T j` the
resolvent tower `U_j = V_q^{j-1} (Δ_1 ⋯ Δ_j)^{-1} Θ_{0,1}` (indices from zero,
`tower_closed`), which satisfies the chain equations (mixed:chain)
(`U_chain`), and `back` is (mixed:back), obtained from the beta lemma
`BetaII.MixedChain.mixedBack`. `toSeries_sol` is the printed power-series
equation. `ev_sol`, `ev_U_zero`, `ev_U_succ` give the same equations at
values in the open unit disc.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Finset

/-- One constant equation of Theorem 5.6 with the printed hypotheses:
`a, b` are units of `ℤ_(ℓ)`, the letters `d ∈ I` satisfy `d > 1` and
`(d, qℓ) = 1`, and `c_d ∈ ℤ_(ℓ)`. -/
structure ConstEq (l q : ℕ) where
  a : ℚ
  b : ℚ
  I : Finset ℕ
  c : ℕ → ℚ
  unit_a : a.num.natAbs.Coprime l ∧ a.den.Coprime l
  unit_b : b.num.natAbs.Coprime l ∧ b.den.Coprime l
  letters : ∀ d ∈ I, 1 < d ∧ Nat.Coprime d (q * l)
  integral : ∀ d ∈ I, (c d).den.Coprime l

/-- The symbol `T` as an element of the algebra of formal dilations
(the coefficient of `V_d` at `d`). Distinct symbols means distinct elements. -/
def ConstEq.symbol {l q : ℕ} (E : ConstEq l q) : ℕ →₀ ℚ :=
  Finsupp.single 1 E.a + Finsupp.single l E.b +
    ∑ d ∈ E.I, Finsupp.single d ((l : ℚ) * E.c d)

theorem ConstEq.mem_support {l q : ℕ} (E : ConstEq l q) {d : ℕ}
    (hd : d ∈ E.symbol.support) : d = 1 ∨ d = l ∨ d ∈ E.I := by
  classical
  unfold ConstEq.symbol at hd
  rcases Finset.mem_union.mp (Finsupp.support_add hd) with h | h
  · rcases Finset.mem_union.mp (Finsupp.support_add h) with h' | h'
    · exact Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h'))
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h')))
  · right; right
    obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hde)]
    exact he

/-- Every letter of a symbol is positive and prime to `q`. -/
theorem ConstEq.support_coprime {l q : ℕ} (hl : 0 < l) (hql : Nat.Coprime q l)
    (E : ConstEq l q) {d : ℕ} (hd : d ∈ E.symbol.support) : 0 < d ∧ Nat.Coprime d q := by
  rcases E.mem_support hd with rfl | rfl | h
  · exact ⟨Nat.one_pos, Nat.coprime_one_left q⟩
  · exact ⟨hl, hql.symm⟩
  · obtain ⟨h1, h2⟩ := E.letters d h
    exact ⟨by omega, Nat.Coprime.coprime_dvd_right (dvd_mul_right q l) h2⟩

variable {K : Type*} [Field K]

/-- `Δ_T = 1 - V_q T`. -/
def delta (q : ℕ) (T : ℕ →₀ ℚ) : ArithmeticFunction K := 1 - dil q * op T

theorem delta_one {q : ℕ} (hq : q ≠ 1) (T : ℕ →₀ ℚ) :
    (delta q T : ArithmeticFunction K) 1 = 1 := by
  have e : (delta q T : ArithmeticFunction K) 1 =
      (1 : ArithmeticFunction K) 1 + -((dil q * op T : ArithmeticFunction K) 1) := by
    rw [delta, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  rw [e, ArithmeticFunction.one_one, ArithmeticFunction.mul_apply_one, dil_apply]
  simp [Ne.symm hq]

theorem isUnit_delta {q : ℕ} (hq : q ≠ 1) (T : ℕ →₀ ℚ) :
    IsUnit (delta q T : ArithmeticFunction K) :=
  ArithmeticFunction.isUnit_iff_isUnit_apply_one.mpr (by rw [delta_one hq]; exact isUnit_one)

/-- The normalized solution of `w = g + V_q T w`. -/
def sol (q : ℕ) (T : ℕ →₀ ℚ) (g : ArithmeticFunction K) : ArithmeticFunction K :=
  Ring.inverse (delta q T) * g

theorem delta_mul_sol {q : ℕ} (hq : q ≠ 1) (T : ℕ →₀ ℚ) (g : ArithmeticFunction K) :
    delta q T * sol q T g = g := by
  rw [sol, ← mul_assoc, Ring.mul_inverse_cancel _ (isUnit_delta hq T), one_mul]

theorem sol_eq {q : ℕ} (hq : q ≠ 1) (T : ℕ →₀ ℚ) (g : ArithmeticFunction K) :
    sol q T g = g + dil q * (op T * sol q T g) := by
  have h := delta_mul_sol (K := K) hq T g
  rw [delta] at h
  linear_combination h

/-- Uniqueness: the equation determines the solution. -/
theorem eq_sol {q : ℕ} (hq : q ≠ 1) (T : ℕ →₀ ℚ) {g w : ArithmeticFunction K}
    (hw : w = g + dil q * (op T * w)) : w = sol q T g := by
  have h : delta q T * w = g := by
    rw [delta]
    linear_combination hw
  rw [sol, ← h, ← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_delta hq T), one_mul]

/-- The solution `W` of one constant equation. -/
def W (q : ℕ) (T : ℕ →₀ ℚ) : ArithmeticFunction K := sol q T theta

/-- The resolvent tower, indexed from zero: `U 0 = Δ_0^{-1} Θ`,
`U (j+1) = Δ_{j+1}^{-1} V_q U j`. -/
def U (q : ℕ) (T : ℕ → ℕ →₀ ℚ) : ℕ → ArithmeticFunction K
  | 0 => sol q (T 0) theta
  | j + 1 => sol q (T (j + 1)) (dil q * U q T j)

/-- The chain equations (mixed:chain). -/
theorem U_chain {q : ℕ} (hq : q ≠ 1) (T : ℕ → ℕ →₀ ℚ) (j : ℕ) :
    ((1 : ArithmeticFunction K) - dil q * op (T j)) * U q T j =
      BetaII.MixedChain.input (dil q) theta (U q T) j := by
  cases j with
  | zero => exact delta_mul_sol (K := K) hq (T 0) theta
  | succ j => exact delta_mul_sol (K := K) hq (T (j + 1)) (dil q * U q T j)

/-- The closed form `U_j = V_q^{j-1} (Δ_1 ⋯ Δ_j)^{-1} Θ_{0,1}` (indices from zero). -/
theorem tower_closed {q : ℕ} (T : ℕ → ℕ →₀ ℚ) (j : ℕ) :
    (U q T j : ArithmeticFunction K) =
      dil q ^ j * Ring.inverse (∏ h ∈ range (j + 1), delta q (T h)) * theta := by
  induction j with
  | zero =>
    simp only [U, sol, pow_zero, one_mul, zero_add, Finset.prod_range_one]
  | succ j ih =>
    rw [U, sol, ih, Finset.prod_range_succ _ (j + 1), Ring.mul_inverse_rev, pow_succ]
    ring

/-- (mixed:back): `W_i = Σ_{j ≤ i} (Π_{h < j} (T_i - T_h)) U_j`, with repeated symbols allowed. -/
theorem back {q : ℕ} (hq : q ≠ 1) (T : ℕ → ℕ →₀ ℚ) (i : ℕ) :
    (W q (T i) : ArithmeticFunction K) =
      ∑ j ∈ range (i + 1), (∏ h ∈ range j, (op (T i) - op (T h))) * U q T j :=
  BetaII.MixedChain.mixedBack (dil q) theta (Ring.inverse (delta q (T i)))
    (fun j => op (T j)) (U q T) i (Ring.inverse_mul_cancel _ (isUnit_delta hq _))
    (fun j _ => U_chain hq T j)

/-- The printed power-series equation `w = g + V_q T w`. -/
theorem toSeries_sol [CharZero K] {q : ℕ} (hq : 2 ≤ q) (T : ℕ →₀ ℚ)
    (hT : ∀ d ∈ T.support, d ≠ 0) (g : ArithmeticFunction K) :
    toSeries (sol q T g) = toSeries g +
      dilate q (∑ d ∈ T.support, PowerSeries.C (T d : K) * dilate d (toSeries (sol q T g))) := by
  conv_lhs => rw [sol_eq (by omega) T g]
  rw [toSeries_add, toSeries_dil_mul' (by omega), toSeries_op_mul T hT]

theorem suppIn_op' (P : ℕ →₀ ℚ) : SuppIn (P.support.erase 0) (op P : ArithmeticFunction K) := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ArithmeticFunction.map_zero
  · exact suppIn_op P n (fun h => hn (Finset.mem_erase.mpr ⟨hpos.ne', h⟩))

/-! ### Values -/

variable {Ω : Type*} [NormedField Ω] [Algebra K Ω]

theorem norm_pow_lt {β : Ω} (hβ : ‖β‖ < 1) {m : ℕ} (hm : m ≠ 0) : ‖β ^ m‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hβ hm

theorem PolyBounded.dil_mul {f : ArithmeticFunction K} (hf : PolyBounded Ω f) (d : ℕ) :
    PolyBounded Ω ((dil d : ArithmeticFunction K) * f) :=
  hf.mul_of_suppIn (suppIn_dil d)

theorem polyBounded_sol {q : ℕ} (hq : 2 ≤ q) (T : ℕ →₀ ℚ) {g : ArithmeticFunction K}
    (hg : PolyBounded Ω g) : PolyBounded Ω (sol q T g) :=
  polyBounded_of_eq hq (suppIn_op T) hg (sol_eq (by omega) T g)

theorem polyBounded_W {q : ℕ} (hq : 2 ≤ q) (T : ℕ →₀ ℚ) :
    PolyBounded Ω (W q T : ArithmeticFunction K) :=
  polyBounded_sol hq T polyBounded_theta

theorem polyBounded_U {q : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ) :
    ∀ j, PolyBounded Ω (U q T j : ArithmeticFunction K)
  | 0 => polyBounded_sol hq _ polyBounded_theta
  | j + 1 => polyBounded_sol hq _ ((polyBounded_U hq T j).dil_mul q)

/-- The equation `w = g + V_q T w` at a value. -/
theorem ev_sol [CompleteSpace Ω] {q : ℕ} (hq : 2 ≤ q) (T : ℕ →₀ ℚ) {g : ArithmeticFunction K}
    (hg : PolyBounded Ω g) {β : Ω} (hβ : ‖β‖ < 1) :
    ev (sol q T g) β = ev g β + ∑ d ∈ T.support.erase 0,
      algebraMap K Ω ((op T : ArithmeticFunction K) d) * ev (sol q T g) (β ^ (q * d)) := by
  have hs := polyBounded_sol hq T hg
  have hq0 : q ≠ 0 := by omega
  have ht := hs.mul_of_suppIn (suppIn_op' T)
  conv_lhs => rw [sol_eq (by omega) T g]
  rw [ev_add (hg.summable hβ) ((ht.dil_mul q).summable hβ),
    ev_dil_mul hq0 _ _ (ht.summable (norm_pow_lt hβ hq0)),
    ev_mul_of_suppIn (suppIn_op' T) _ _ (fun d _ hd =>
      hs.summable (norm_pow_lt (norm_pow_lt hβ hq0) hd))]
  simp_rw [← pow_mul]

theorem ev_U_zero [CompleteSpace Ω] {q : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ) {β : Ω} (hβ : ‖β‖ < 1) :
    ev (U q T 0 : ArithmeticFunction K) β = β / (1 - β) + ∑ d ∈ (T 0).support.erase 0,
      algebraMap K Ω ((op (T 0) : ArithmeticFunction K) d) *
        ev (U q T 0 : ArithmeticFunction K) (β ^ (q * d)) := by
  rw [← ev_theta (K := K) hβ]
  exact ev_sol hq (T 0) polyBounded_theta hβ

theorem ev_U_succ [CompleteSpace Ω] {q : ℕ} (hq : 2 ≤ q) (T : ℕ → ℕ →₀ ℚ) (j : ℕ) {β : Ω} (hβ : ‖β‖ < 1) :
    ev (U q T (j + 1) : ArithmeticFunction K) β = ev (U q T j : ArithmeticFunction K) (β ^ q) +
      ∑ d ∈ (T (j + 1)).support.erase 0,
        algebraMap K Ω ((op (T (j + 1)) : ArithmeticFunction K) d) *
          ev (U q T (j + 1) : ArithmeticFunction K) (β ^ (q * d)) := by
  have hq0 : q ≠ 0 := by omega
  have h := ev_sol (K := K) hq (T (j + 1)) ((polyBounded_U hq T j).dil_mul q) hβ
  rw [ev_dil_mul hq0 _ _ ((polyBounded_U hq T j).summable (norm_pow_lt hβ hq0))] at h
  exact h

theorem algebraMap_op [CharZero K] (P : ℕ →₀ ℚ) {d : ℕ} (hd : d ≠ 0) :
    algebraMap K Ω ((op P : ArithmeticFunction K) d) = (P d : Ω) := by
  rw [op_apply, ite_eq_right hd, map_ratCast]

end CandidateII.Mixed
