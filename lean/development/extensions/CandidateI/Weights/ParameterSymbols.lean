import ArticleOne.I4BaseOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Corollaries 16.11 and 16.12: the symbols of the parameter derivatives

`symb λ j` is the printed symbol `B_{λ,j}(X) = ∏_{p ∈ S} j_p! X_p^{j_p} / (1 - λ_p X_p)^{j_p + 1}`, given by
its coefficients: `[X^a] B_{λ,j} = ∏_p a_p (a_p - 1) ⋯ (a_p - j_p + 1) λ_p^{a_p - j_p}`, with `0^0 = 1`.

* `symb_regular`: `B_{λ,j}` is a rational function whose denominator is `1` at `0`.
* `dcoef_independent`: in one variable the sequences `n ↦ (n)_j λ^{n-j}` for distinct pairs `(λ, j)`
  are linearly independent (`λ = 0` included).
* `prod_independent`: the products over `p ∈ S` are linearly independent.
* `symb_independent`: the symbols `B_{λ,j}`, `λ ≠ 0`, are linearly independent modulo polynomials.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset

section Field
variable {F : Type*} [Field F]

/-- The coefficients of `j! X^j / (1 - λ X)^(j+1)`: `n (n-1) ⋯ (n-j+1) λ^(n-j)`. -/
def dcoef (l : F) (j n : ℕ) : F := (n.descFactorial j : F) * l ^ (n - j)

theorem dcoef_zero_left (j n : ℕ) : dcoef (0 : F) j n = if n = j then (j.factorial : F) else 0 := by
  unfold dcoef
  rcases lt_trichotomy n j with h | h | h
  · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, zero_mul, ite_eq_right h.ne]
  · subst h
    rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, ite_eq_left rfl]
  · rw [zero_pow (by omega), mul_zero, ite_eq_right h.ne']

/-- The recurrence behind `(1 - λX) B_{λ,j+1} = (j+1) X B_{λ,j}`. -/
theorem dcoef_succ (l : F) (j n : ℕ) :
    dcoef l (j + 1) (n + 1) = l * dcoef l (j + 1) n + (j + 1 : ℕ) * dcoef l j n := by
  unfold dcoef
  rw [Nat.succ_descFactorial_succ, Nat.add_sub_add_right]
  rcases lt_trichotomy n j with h | h | h
  · rw [Nat.descFactorial_of_lt h, Nat.descFactorial_of_lt (show n < j + 1 by omega)]
    simp
  · subst h
    rw [Nat.descFactorial_of_lt (show n < n + 1 by omega)]
    push_cast
    ring
  · obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
    rw [Nat.descFactorial_succ, show j + 1 + d - j = d + 1 by omega,
      show j + 1 + d - (j + 1) = d by omega]
    push_cast
    ring

/-- The pairing of a polynomial with the sequence `(n)_j λ^(n-j)` is the `j`-th derivative at `λ`. -/
theorem pairing (q : Polynomial F) (l : F) (j : ℕ) :
    (Polynomial.derivative^[j] q).eval l = ∑ n ∈ range (q.natDegree + 1), q.coeff n * dcoef l j n := by
  conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_natCast_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_X, dcoef]

/-- One variable: the sequences `(n)_j λ^(n-j)` for distinct `(λ, j)` are linearly independent. -/
theorem dcoef_independent [CharZero F] (H : Finset (F × ℕ)) (d : F × ℕ → F)
    (h : ∀ n, ∑ x ∈ H, d x * dcoef x.1 x.2 n = 0) : ∀ x ∈ H, d x = 0 := by
  classical
  by_contra bad
  push Not at bad
  obtain ⟨y, hy, dy⟩ := bad
  -- a pair `(λ₀, j₀)` with nonzero coefficient and `j₀` maximal for `λ₀`
  obtain ⟨x₀, hx₀, max⟩ := (H.filter fun x => d x ≠ 0 ∧ x.1 = y.1).exists_max_image Prod.snd
    ⟨y, mem_filter.2 ⟨hy, dy, rfl⟩⟩
  obtain ⟨hx, dx, fst⟩ := mem_filter.1 hx₀
  let J := H.sup Prod.snd
  let r : Polynomial F := ∏ l ∈ (H.image Prod.fst).erase x₀.1,
    (Polynomial.X - Polynomial.C l) ^ (J + 1)
  let q : Polynomial F := (Polynomial.X - Polynomial.C x₀.1) ^ x₀.2 * r
  have r0 : r ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero l)
  have q0 : q ≠ 0 := mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) r0
  have sum0 : ∑ x ∈ H, d x * (Polynomial.derivative^[x.2] q).eval x.1 = 0 := by
    simp only [pairing, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ => ?_
    have := congrArg (fun z => q.coeff n * z) (h n)
    simp only [mul_zero, Finset.mul_sum] at this
    rw [← this]
    exact Finset.sum_congr rfl fun x _ => by ring
  have root (l : F) (k m : ℕ) (hk : k < m) (dv : (Polynomial.X - Polynomial.C l) ^ m ∣ q) :
      (Polynomial.derivative^[k] q).eval l = 0 :=
    Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity
      (hk.trans_le ((Polynomial.le_rootMultiplicity_iff q0).2 dv))
  rw [Finset.sum_eq_single x₀] at sum0
  · have ev : (Polynomial.derivative^[x₀.2] q).eval x₀.1 = 0 :=
      (mul_eq_zero.1 sum0).resolve_left dx
    have all : ∀ m ≤ x₀.2, (Polynomial.derivative^[m] q).IsRoot x₀.1 := by
      intro m hm
      rcases hm.lt_or_eq with lt | rfl
      · exact root _ _ _ lt (dvd_mul_right _ _)
      · exact ev
    have mult := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative q0).2 all
    have dv : (Polynomial.X - Polynomial.C x₀.1) ^ (x₀.2 + 1) ∣ q :=
      (Polynomial.le_rootMultiplicity_iff q0).1 (Nat.succ_le_of_lt mult)
    rw [pow_succ] at dv
    have dv' : Polynomial.X - Polynomial.C x₀.1 ∣ r :=
      (mul_dvd_mul_iff_left (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero x₀.1))).1 dv
    have z := Polynomial.dvd_iff_isRoot.1 dv'
    rw [Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at z
    obtain ⟨l, hl, z⟩ := z
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at z
    exact (mem_erase.1 hl).1 (sub_eq_zero.1 (eq_zero_of_pow_eq_zero z)).symm
  · intro x hxH ne
    by_cases dx0 : d x = 0
    · rw [dx0, zero_mul]
    by_cases e : x.1 = x₀.1
    · have le := max x (mem_filter.2 ⟨hxH, dx0, e.trans fst⟩)
      have ne2 : x.2 ≠ x₀.2 := fun e2 => ne (Prod.ext e e2)
      rw [e, root _ _ _ (lt_of_le_of_ne le ne2) (dvd_mul_right _ _), mul_zero]
    · have hJ : x.2 ≤ J := Finset.le_sup (f := Prod.snd) hxH
      have dv : (Polynomial.X - Polynomial.C x.1) ^ (J + 1) ∣ q :=
        (Finset.dvd_prod_of_mem (fun l => (Polynomial.X - Polynomial.C l) ^ (J + 1))
          (mem_erase.2 ⟨e, mem_image_of_mem _ hxH⟩)).trans (dvd_mul_left _ _)
      rw [root _ _ _ (Nat.lt_succ_of_le hJ) dv, mul_zero]
  · exact fun no => absurd hx no

/-- Several variables: the products of such sequences are linearly independent. -/
theorem prod_independent [CharZero F] {S : Type*} [Fintype S] [DecidableEq S]
    (X : Finset (S → F × ℕ)) (c : (S → F × ℕ) → F)
    (h : ∀ a : S → ℕ, ∑ x ∈ X, c x * ∏ p, dcoef (x p).1 (x p).2 (a p) = 0) : ∀ x ∈ X, c x = 0 := by
  classical
  have key : ∀ (T : Finset S) (X : Finset (S → F × ℕ)),
      (∀ a : S → ℕ, ∑ x ∈ X, c x * ∏ p ∈ T, dcoef (x p).1 (x p).2 (a p) = 0) →
      ∀ y : S → F × ℕ, ∑ x ∈ X with ∀ p ∈ T, x p = y p, c x = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro X h y
      have := h 0
      simpa using this
    | @insert q T hq ih =>
      intro X h y
      -- fix the other coordinates and separate the values of `x q`
      have sep : ∀ a : S → ℕ, ∑ x ∈ X with x q = y q,
          c x * ∏ p ∈ T, dcoef (x p).1 (x p).2 (a p) = 0 := by
        intro a
        by_cases mem : y q ∈ X.image fun x => x q
        · refine dcoef_independent (X.image fun x => x q) (fun η => ∑ x ∈ X with x q = η,
            c x * ∏ p ∈ T, dcoef (x p).1 (x p).2 (a p)) (fun n => ?_) _ mem
          rw [← h (Function.update a q n),
            ← Finset.sum_fiberwise_of_maps_to (s := X) (t := X.image fun x => x q)
              (g := fun x => x q) (fun x hx => mem_image_of_mem (fun x => x q) hx)]
          refine Finset.sum_congr rfl fun η _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          have pr : ∏ p ∈ T, dcoef (x p).1 (x p).2 (Function.update a q n p) =
              ∏ p ∈ T, dcoef (x p).1 (x p).2 (a p) := Finset.prod_congr rfl fun p hp => by
            rw [Function.update_of_ne (show p ≠ q by rintro rfl; exact hq hp)]
          rw [prod_insert hq, Function.update_self, (mem_filter.1 hx).2, pr]
          ring
        · refine Finset.sum_eq_zero fun x hx => ?_
          exact absurd ((mem_filter.1 hx).2 ▸ mem_image_of_mem (fun x => x q) (mem_filter.1 hx).1)
            mem
      have := ih _ sep y
      rw [Finset.filter_filter] at this
      rw [← this]
      refine Finset.sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
      rw [forall_mem_insert]
  intro x hx
  have := key univ X h x
  rw [Finset.sum_eq_single x] at this
  · exact this
  · intro y hy ne
    exact absurd (funext fun p => (mem_filter.1 hy).2 p (mem_univ p)) ne
  · exact fun no => absurd (mem_filter.2 ⟨hx, fun _ _ => rfl⟩) no

end Field

/-! ### The symbols -/

open ArticleI ArticleI.Manuscript

variable {S : Alphabet}

/-- The symbol `B_{λ,j}`, by its coefficients. -/
def symb (l : S → K) (j : S → ℕ) : RowRing S := fun a => ∏ p, dcoef (l p) (j p) (a p)

theorem coeff_symb (l : S → K) (j : S → ℕ) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (symb l j) = ∏ p, dcoef (l p) (j p) (a p) := rfl

/-- If `(1 - l X_q) B = P B'` with `B'` regular and `P` a polynomial, then `B` is regular. -/
theorem regular_step (q : S) (l : K) {B B' : RowRing S} (P : MvPolynomial S K)
    (h : ((1 - MvPolynomial.C l * MvPolynomial.X q : MvPolynomial S K) : RowRing S) * B =
      (P : RowRing S) * B') (reg : RegularOperator S B') : RegularOperator S B := by
  obtain ⟨N, D, one, e⟩ := reg
  refine ⟨P * N, D * (1 - MvPolynomial.C l * MvPolynomial.X q), ?_, ?_⟩
  · simp [one]
  · rw [MvPolynomial.coe_mul, mul_assoc, h, mul_left_comm, e, ← MvPolynomial.coe_mul]

theorem coeff_linear (q : S) (l : K) (B : RowRing S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a
      (((1 - MvPolynomial.C l * MvPolynomial.X q : MvPolynomial S K) : RowRing S) * B) =
      MvPowerSeries.coeff a B - l * (if 1 ≤ a q then
        MvPowerSeries.coeff (a - Finsupp.single q 1) B else 0) := by
  classical
  have e : ((1 - MvPolynomial.C l * MvPolynomial.X q : MvPolynomial S K) : RowRing S) =
      1 - MvPowerSeries.monomial (Finsupp.single q 1) l := by
    have : (1 - MvPolynomial.C l * MvPolynomial.X q : MvPolynomial S K) =
        MvPolynomial.monomial 0 1 - MvPolynomial.monomial (Finsupp.single q 1) l := by
      rw [MvPolynomial.C_mul_X_eq_monomial]
      rfl
    rw [this]
    ext b
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sub, map_sub, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_one]
    simp only [eq_comm]
  rw [e, sub_mul, one_mul, map_sub, MvPowerSeries.coeff_monomial_mul]
  congr 1
  have le : Finsupp.single q 1 ≤ a ↔ 1 ≤ a q := Finsupp.single_le_iff
  simp only [le]
  split_ifs <;> simp

theorem coeff_monomial_mul_symb (q : S) (c : K) (B : RowRing S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a
      (((MvPolynomial.monomial (Finsupp.single q 1) c : MvPolynomial S K) : RowRing S) * B) =
      if 1 ≤ a q then c * MvPowerSeries.coeff (a - Finsupp.single q 1) B else 0 := by
  classical
  rw [MvPolynomial.coe_monomial, MvPowerSeries.coeff_monomial_mul]
  have le : Finsupp.single q 1 ≤ a ↔ 1 ≤ a q := Finsupp.single_le_iff
  simp only [le]

theorem sub_single_apply (a : S →₀ ℕ) (q p : S) :
    (a - Finsupp.single q 1 : S →₀ ℕ) p = if p = q then a q - 1 else a p := by
  classical
  rw [Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [ite_eq_right (fun e => h e.symm), ite_eq_right h, Nat.sub_zero]

theorem prod_split (q : S) (f : S → K) : ∏ p, f p = f q * ∏ p ∈ univ.erase q, f p :=
  (Finset.mul_prod_erase _ _ (mem_univ q)).symm

/-- The value of `symb` at `a - e_q`, split at `q`. -/
theorem coeff_symb_sub (l : S → K) (j : S → ℕ) (a : S →₀ ℕ) (q : S) :
    MvPowerSeries.coeff (a - Finsupp.single q 1) (symb l j) =
      dcoef (l q) (j q) (a q - 1) * ∏ p ∈ univ.erase q, dcoef (l p) (j p) (a p) := by
  rw [coeff_symb, prod_split q, sub_single_apply, ite_eq_left rfl]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [sub_single_apply, ite_eq_right (mem_erase.1 hp).1]

/-- `(1 - λ_q X_q) B_{λ,j} = B_{λ',j}` if `j_q = 0`; `λ'` is `λ` with `λ'_q = 0`. -/
theorem linear_zero (q : S) (l : S → K) (j : S → ℕ) (hj : j q = 0) :
    ((1 - MvPolynomial.C (l q) * MvPolynomial.X q : MvPolynomial S K) : RowRing S) * symb l j =
      ((1 : MvPolynomial S K) : RowRing S) * symb (Function.update l q 0) j := by
  classical
  refine MvPowerSeries.ext fun a => ?_
  rw [coeff_linear, MvPolynomial.coe_one, one_mul, coeff_symb_sub, coeff_symb, coeff_symb,
    prod_split q, prod_split q (fun p => dcoef (Function.update l q 0 p) (j p) (a p)),
    Function.update_self, hj, dcoef_zero_left]
  have rest : ∏ p ∈ univ.erase q, dcoef (Function.update l q 0 p) (j p) (a p) =
      ∏ p ∈ univ.erase q, dcoef (l p) (j p) (a p) :=
    Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (mem_erase.1 hp).1]
  rw [rest]
  rcases Nat.eq_zero_or_pos (a q) with h | h
  · rw [h, ite_eq_right (by omega), ite_eq_left rfl]
    simp [dcoef]
  · have h : 1 ≤ a q := h
    obtain ⟨n, hn⟩ : ∃ n, a q = n + 1 := ⟨a q - 1, by omega⟩
    rw [ite_eq_left h, ite_eq_right (show ¬ a q = 0 by omega), hn, Nat.add_sub_cancel]
    simp only [dcoef, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero, zero_mul]
    ring

/-- `(1 - λ_q X_q) B_{λ,j} = (k+1) X_q B_{λ,j'}` if `j_q = k + 1`; `j'` is `j` with `j'_q = k`. -/
theorem linear_succ (q : S) (l : S → K) (j : S → ℕ) (k : ℕ) (hj : j q = k + 1) :
    ((1 - MvPolynomial.C (l q) * MvPolynomial.X q : MvPolynomial S K) : RowRing S) * symb l j =
      ((MvPolynomial.monomial (Finsupp.single q 1) ((k + 1 : ℕ) : K) : MvPolynomial S K) :
        RowRing S) * symb l (Function.update j q k) := by
  classical
  refine MvPowerSeries.ext fun a => ?_
  rw [coeff_linear, coeff_monomial_mul_symb, coeff_symb_sub, coeff_symb_sub, coeff_symb,
    prod_split q, hj, Function.update_self]
  have rest : ∏ p ∈ univ.erase q, dcoef (l p) (Function.update j q k p) (a p) =
      ∏ p ∈ univ.erase q, dcoef (l p) (j p) (a p) :=
    Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (mem_erase.1 hp).1]
  rw [rest]
  rcases Nat.eq_zero_or_pos (a q) with h | h
  · rw [h, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp [dcoef]
  · have h : 1 ≤ a q := h
    obtain ⟨n, hn⟩ : ∃ n, a q = n + 1 := ⟨a q - 1, by omega⟩
    rw [ite_eq_left h, ite_eq_left h, hn, Nat.add_sub_cancel, dcoef_succ]
    ring

/-- At the zero vector the symbol is a monomial: `B_{0,j} = ∏_p j_p! X_p^{j_p}`. -/
theorem symb_zero (j : S → ℕ) : symb 0 j =
    ((MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j) (∏ p, ((j p).factorial : K)) :
      MvPolynomial S K) : RowRing S) := by
  classical
  refine MvPowerSeries.ext fun a => ?_
  rw [coeff_symb, MvPolynomial.coe_monomial, MvPowerSeries.coeff_monomial]
  simp only [Pi.zero_apply, dcoef_zero_left]
  rw [Fintype.prod_ite_zero]
  have same : (∀ p, a p = j p) ↔ a = Finsupp.equivFunOnFinite.symm j :=
    ⟨fun h => Finsupp.ext h, fun h p => by rw [h]; rfl⟩
  exact if_congr same rfl rfl

/-- Every `B_{λ,j}` is a rational function with denominator `1` at `0`. -/
theorem symb_regular (l : S → K) (j : S → ℕ) : RegularOperator S (symb l j) := by
  classical
  have key : ∀ T : Finset S, ∀ (l : S → K) (j : S → ℕ), (∀ p ∉ T, l p = 0) →
      RegularOperator S (symb l j) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro l j h
      have : l = 0 := funext fun p => h p (notMem_empty p)
      subst this
      refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j)
        (∏ p, ((j p).factorial : K)), 1, by simp, ?_⟩
      rw [MvPolynomial.coe_one, one_mul, symb_zero]
    | @insert q T hq ih =>
      intro l j h
      induction hk : j q generalizing j with
      | zero =>
        refine regular_step q (l q) 1 (linear_zero q l j hk) (ih _ j fun p hp => ?_)
        by_cases e : p = q
        · subst e; exact Function.update_self ..
        · rw [Function.update_of_ne e]
          exact h p fun m => (mem_insert.1 m).elim e hp
      | succ k ihk =>
        exact regular_step q (l q) _ (linear_succ q l j k hk)
          (ihk (Function.update j q k) (Function.update_self ..))
  exact key univ l j fun p hp => absurd (mem_univ p) hp

/-- **The symbols `B_{λ,j}` with `λ ≠ 0` are linearly independent modulo polynomials.** -/
theorem symb_independent (X : Finset ((S → K) × (S → ℕ))) (c : (S → K) × (S → ℕ) → K)
    (nz : ∀ x ∈ X, x.1 ≠ 0)
    (h : ∑ x ∈ X, c x • symb x.1 x.2 ∈ I4Base.Operators.polynomialRows S) : ∀ x ∈ X, c x = 0 := by
  classical
  obtain ⟨P, hP⟩ := I4Base.Operators.mem_polynomialRows.1 h
  let e : (S → K) × (S → ℕ) → S → K × ℕ := fun x p => (x.1 p, x.2 p)
  have e_inj : Function.Injective e := by
    intro x y h
    exact Prod.ext (funext fun p => congrArg Prod.fst (congrFun h p))
      (funext fun p => congrArg Prod.snd (congrFun h p))
  let z : (S →₀ ℕ) → (S → K) × (S → ℕ) := fun b => (0, b)
  have z_inj : Function.Injective z := fun b b' h => DFunLike.coe_injective (congrArg Prod.snd h)
  let fact : (S →₀ ℕ) → K := fun b => ∏ p, ((b p).factorial : K)
  have fact0 (b : S →₀ ℕ) : fact b ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  -- all the terms on one side, indexed by the pairs `(λ, j)`; the polynomial has `λ = 0`
  let Y := X ∪ P.support.image z
  let c' : (S → K) × (S → ℕ) → K := fun x =>
    if x.1 = 0 then -(P.coeff (Finsupp.equivFunOnFinite.symm x.2) *
      (fact (Finsupp.equivFunOnFinite.symm x.2))⁻¹) else c x
  have disj : Disjoint X (P.support.image z) := by
    rw [disjoint_left]
    rintro x hx hy
    obtain ⟨b, _, rfl⟩ := mem_image.1 hy
    exact nz _ hx rfl
  have zero (a : S → ℕ) : ∑ x ∈ Y, c' x * ∏ p, dcoef (x.1 p) (x.2 p) (a p) = 0 := by
    let a' : S →₀ ℕ := Finsupp.equivFunOnFinite.symm a
    rw [Finset.sum_union disj, Finset.sum_image fun x _ y _ h => z_inj h]
    have h1 : ∑ x ∈ X, c' x * ∏ p, dcoef (x.1 p) (x.2 p) (a p) = P.coeff a' := by
      rw [← MvPolynomial.coeff_coe, hP, map_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [c']
      rw [ite_eq_right (nz x hx), MvPowerSeries.coeff_smul, coeff_symb]
      rfl
    have h2 : ∑ b ∈ P.support, c' (z b) * ∏ p, dcoef ((z b).1 p) ((z b).2 p) (a p) =
        -P.coeff a' := by
      have term (b : S →₀ ℕ) : c' (z b) * ∏ p, dcoef ((z b).1 p) ((z b).2 p) (a p) =
          if b = a' then -P.coeff a' else 0 := by
        have hb : Finsupp.equivFunOnFinite.symm (z b).2 = b := Finsupp.equivFunOnFinite.symm_apply_apply b
        simp only [c']
        rw [ite_eq_left rfl, hb]
        have pr : ∏ p, dcoef ((z b).1 p) ((z b).2 p) (a p) = if b = a' then fact b else 0 := by
          have : ∀ p, dcoef ((z b).1 p) ((z b).2 p) (a p) =
              if a p = b p then ((b p).factorial : K) else 0 := fun p => dcoef_zero_left _ _
          simp only [this]
          rw [Fintype.prod_ite_zero]
          refine if_congr ⟨fun h => Finsupp.ext fun p => (h p).symm, fun h p => ?_⟩ rfl rfl
          rw [h]
          rfl
        rw [pr]
        by_cases e : b = a'
        · rw [ite_eq_left e, ite_eq_left e, e, neg_mul, mul_assoc, inv_mul_cancel₀ (fact0 _),
            mul_one]
        · rw [ite_eq_right e, ite_eq_right e, mul_zero]
      rw [Finset.sum_congr rfl fun b _ => term b, Finset.sum_ite_eq' P.support a']
      split_ifs with m
      · rfl
      · rw [MvPolynomial.notMem_support_iff.1 m, neg_zero]
    rw [h1, h2, add_neg_cancel]
  intro x hx
  let inv : (S → K × ℕ) → (S → K) × (S → ℕ) := fun y => (fun p => (y p).1, fun p => (y p).2)
  have ind := prod_independent (Y.image e) (fun y => c' (inv y)) (fun a => by
    rw [Finset.sum_image fun x _ y _ h => e_inj h]
    exact zero a) (e x) (mem_image_of_mem e (mem_union_left _ hx))
  have cx : c' x = c x := by
    simp only [c']
    exact ite_eq_right (nz x hx)
  rw [← cx]
  exact ind

end
end CandidateI.Weights
