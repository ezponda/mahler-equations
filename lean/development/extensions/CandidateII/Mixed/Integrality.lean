import CandidateII.Mixed.Values

/-!
# Integrality of the solutions and of the divided differences

Lemma `mixed:diff` (a) (Article II, Lemma 5.8) and the text before Theorem 5.6
state that `W_i` and the divided differences `W_{[j]}` lie in `z ℤ_(ℓ)[[z]]`.
Here `Integral l f` says that every coefficient of `f` is the image of a
rational number whose denominator is prime to `ℓ`; the constant term of an
arithmetic function is zero by definition. `integral_sol` is the printed
argument: each coefficient of `w = g + V_q S w` is a `ℤ_(ℓ)`-combination of
`g` and of coefficients of smaller index.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Finset

/-- A rational number lies in `ℤ_(ℓ)`. -/
def RatLInt (l : ℕ) (r : ℚ) : Prop := r.den.Coprime l

theorem RatLInt.add {l : ℕ} {r s : ℚ} (hr : RatLInt l r) (hs : RatLInt l s) :
    RatLInt l (r + s) :=
  Nat.Coprime.coprime_dvd_left (Rat.add_den_dvd r s) (Nat.coprime_mul_iff_left.mpr ⟨hr, hs⟩)

theorem RatLInt.mul {l : ℕ} {r s : ℚ} (hr : RatLInt l r) (hs : RatLInt l s) :
    RatLInt l (r * s) :=
  Nat.Coprime.coprime_dvd_left (Rat.mul_den_dvd r s) (Nat.coprime_mul_iff_left.mpr ⟨hr, hs⟩)

theorem ratLInt_zero (l : ℕ) : RatLInt l 0 := by
  simp [RatLInt]

theorem ratLInt_one (l : ℕ) : RatLInt l 1 := by
  simp [RatLInt]

theorem ratLInt_natCast (l n : ℕ) : RatLInt l (n : ℚ) := by
  simp [RatLInt]

variable {K : Type*} [Field K]

/-- An element of `K` that is the image of an element of `ℤ_(ℓ)`. -/
def LInt (l : ℕ) (x : K) : Prop := ∃ r : ℚ, RatLInt l r ∧ x = (r : K)

theorem lInt_cast {l : ℕ} {r : ℚ} (hr : RatLInt l r) : LInt l (r : K) := ⟨r, hr, rfl⟩

theorem lInt_zero (l : ℕ) : LInt l (0 : K) := ⟨0, ratLInt_zero l, by simp⟩

theorem lInt_one (l : ℕ) : LInt l (1 : K) := ⟨1, ratLInt_one l, by simp⟩

theorem LInt.add [CharZero K] {l : ℕ} {x y : K} (hx : LInt l x) (hy : LInt l y) : LInt l (x + y) := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  exact ⟨r + s, hr.add hs, (Rat.cast_add r s).symm⟩

theorem LInt.mul [CharZero K] {l : ℕ} {x y : K} (hx : LInt l x) (hy : LInt l y) : LInt l (x * y) := by
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ := hy
  exact ⟨r * s, hr.mul hs, (Rat.cast_mul r s).symm⟩

theorem lInt_sum [CharZero K] {l : ℕ} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, LInt l (f i)) :
    LInt l (∑ i ∈ s, f i) :=
  Finset.sum_induction f (LInt l) (fun _ _ => LInt.add) (lInt_zero l) h

/-- All coefficients lie in `ℤ_(ℓ)`. -/
def Integral (l : ℕ) (f : ArithmeticFunction K) : Prop := ∀ n, LInt l (f n)

theorem integral_theta (l : ℕ) : Integral l (theta : ArithmeticFunction K) := by
  intro n
  rw [theta_apply]
  split_ifs
  · exact lInt_zero l
  · exact lInt_one l

theorem integral_op {l : ℕ} {P : ℕ →₀ ℚ} (hP : ∀ d, RatLInt l (P d)) :
    Integral l (op P : ArithmeticFunction K) := by
  intro n
  rw [op_apply]
  split_ifs
  · exact lInt_zero l
  · exact lInt_cast (hP n)

theorem integral_dil_mul {l q : ℕ} (hq : q ≠ 0) {f : ArithmeticFunction K} (hf : Integral l f) :
    Integral l (dil q * f) := by
  intro n
  rw [dil_mul_apply hq]
  split_ifs
  · exact hf _
  · exact lInt_zero l

/-- The solution of `w = g + V_q S w` has coefficients in `ℤ_(ℓ)` when `g` and the
operator `S` do. -/
theorem integral_sol [CharZero K] {l q : ℕ} (hq : 2 ≤ q) {S : ℕ →₀ ℚ} (hS : ∀ d, RatLInt l (S d))
    {g : ArithmeticFunction K} (hg : Integral l g) : Integral l (sol q S g) := by
  have e := sol_eq (K := K) (by omega : q ≠ 1) S g
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ArithmeticFunction.map_zero]
      exact lInt_zero l
    rw [e, ArithmeticFunction.add_apply, dil_mul_apply (by omega : q ≠ 0)]
    refine (hg n).add ?_
    split_ifs with hqn
    · rw [mul_apply_of_suppIn (suppIn_op S)]
      refine lInt_sum _ _ fun d _ => ?_
      split_ifs with hd
      · refine (integral_op hS d).mul (ih _ ?_)
        calc n / q / d ≤ n / q := Nat.div_le_self _ _
          _ < n := Nat.div_lt_self hn (by omega)
      · exact lInt_zero l
    · exact lInt_zero l

/-- `W ∈ z ℤ_(ℓ)[[z]]` for an operator with coefficients in `ℤ_(ℓ)`. -/
theorem integral_W [CharZero K] {l q : ℕ} (hq : 2 ≤ q) {S : ℕ →₀ ℚ} (hS : ∀ d, RatLInt l (S d)) :
    Integral l (W q S : ArithmeticFunction K) :=
  integral_sol hq hS (integral_theta l)

/-- The divided differences `W_{[j+1]} = U q S j` lie in `z ℤ_(ℓ)[[z]]`
(Lemma `mixed:diff` (a)), for any operators with coefficients in `ℤ_(ℓ)`. -/
theorem integral_U [CharZero K] {l q : ℕ} (hq : 2 ≤ q) {S : ℕ → ℕ →₀ ℚ} (hS : ∀ j d, RatLInt l (S j d)) :
    ∀ j, Integral l (U q S j : ArithmeticFunction K)
  | 0 => integral_sol hq (hS 0) (integral_theta l)
  | j + 1 => integral_sol hq (hS (j + 1)) (integral_dil_mul (by omega) (integral_U hq hS j))

/-- The weight operator of a constant equation has coefficients in `ℤ_(ℓ)`. -/
theorem ConstEq.symbol_ratLInt {l q : ℕ} (E : ConstEq l q) (d : ℕ) :
    RatLInt l (E.symbol d) := by
  classical
  have hs : ∀ (x : ℕ) (y : ℚ), RatLInt l y → RatLInt l (Finsupp.single x y d) := by
    intro x y hy
    rw [Finsupp.single_apply]
    split_ifs
    · exact hy
    · exact ratLInt_zero l
  rw [ConstEq.symbol, Finsupp.add_apply, Finsupp.add_apply, Finsupp.finsetSum_apply]
  refine ((hs _ _ E.unit_a.2).add (hs _ _ E.unit_b.2)).add ?_
  exact Finset.sum_induction _ (RatLInt l) (fun _ _ => RatLInt.add) (ratLInt_zero l)
    fun e he => hs _ _ ((ratLInt_natCast l l).mul (E.integral e he))

theorem chainSymbols_ratLInt {l q r : ℕ} (E : Fin r → ConstEq l q) (j d : ℕ) :
    RatLInt l (chainSymbols E j d) := by
  unfold chainSymbols
  split_ifs
  · exact ConstEq.symbol_ratLInt _ d
  · rw [Finsupp.coe_zero, Pi.zero_apply]
    exact ratLInt_zero l

/-- **Text before Theorem 5.6**: `W_i ∈ z ℤ_(ℓ)[[z]]`. -/
theorem integral_W_const [CharZero K] {l q : ℕ} (hq : 2 ≤ q) (E : ConstEq l q) :
    Integral l (W q E.symbol : ArithmeticFunction K) :=
  integral_W hq E.symbol_ratLInt

/-- **Lemma `mixed:diff` (a), integrality**: the divided differences
`W_{[j+1]} = U q S j` of the weight operators `S_i` of constant equations lie in
`z ℤ_(ℓ)[[z]]`. -/
theorem integral_divided_differences [CharZero K] {l q r : ℕ} (hq : 2 ≤ q) (E : Fin r → ConstEq l q)
    (j : ℕ) : Integral l (U q (chainSymbols E) j : ArithmeticFunction K) :=
  integral_U hq (chainSymbols_ratLInt E) j

end CandidateII.Mixed
