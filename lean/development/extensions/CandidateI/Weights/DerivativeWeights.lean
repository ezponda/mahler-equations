import CandidateI.Weights.ParameterSymbols
import ArticleOne.BWeights
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Corollary 16.11, second family: the weights of the parameter derivatives

For the seed `z / (1 - z)` the Taylor coefficient of index `n` is the product over `p ∈ S` of
`∑_{u ≤ ν_p(n)} u (u-1) ⋯ (u-j_p+1) λ_p^{u - j_p}`, `0^0 = 1` (`partialSum`).

* `partialSum_zero`: for `λ = 0` it is `j!` times the indicator of `j ≤ N`.
* `partialSum_poly`: for a root of unity `λ`, `λ^b = 1`, there are polynomials `P_0, …, P_{b-1}` with
  `partialSum λ j N = P_{N mod b}(N)` for every `N ≥ 0`.
* `derivWeight`: the product is a weight of the form (1.4) (`I6B.Weight`), and `derivWeight_seq` is its value.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI ArticleI.Manuscript I6B

/-- `∑_{u=0}^{N} (u)_j λ^{u-j}`; the terms with `u < j` are zero. -/
def partialSum (l : K) (j N : ℕ) : K := ∑ u ∈ range (N + 1), dcoef l j u

theorem partialSum_zero (j N : ℕ) :
    partialSum 0 j N = if j ≤ N then (j.factorial : K) else 0 := by
  unfold partialSum
  simp only [dcoef_zero_left]
  rw [Finset.sum_ite_eq' (range (N + 1)) j]
  simp only [mem_range, Nat.lt_succ_iff]

/-- `(1 - λ) ∑_{u ≤ N} (u)_{j+1} λ^{u-j-1} = (j+1) ∑_{u ≤ N} (u)_j λ^{u-j} - (N+1)_{j+1} λ^{N-j}`. -/
theorem partialSum_succ (l : K) (j N : ℕ) :
    (1 - l) * partialSum l (j + 1) N = (j + 1 : ℕ) * partialSum l j N - dcoef l (j + 1) (N + 1) := by
  induction N with
  | zero =>
    have h0 : dcoef l (j + 1) 0 = 0 := by simp [dcoef]
    have h1 := dcoef_succ l j 0
    rw [h0, mul_zero, zero_add, zero_add] at h1
    unfold partialSum
    rw [zero_add, sum_range_one, sum_range_one, h0, h1]
    ring
  | succ N ih =>
    have s1 : partialSum l (j + 1) (N + 1) = partialSum l (j + 1) N + dcoef l (j + 1) (N + 1) :=
      sum_range_succ _ _
    have s2 : partialSum l j (N + 1) = partialSum l j N + dcoef l j (N + 1) := sum_range_succ _ _
    rw [s1, s2, mul_add, ih, dcoef_succ l j (N + 1)]
    ring

theorem partialSum_base (l : K) (N : ℕ) : (1 - l) * partialSum l 0 N = 1 - l ^ (N + 1) := by
  have : partialSum l 0 N = ∑ u ∈ range (N + 1), l ^ u :=
    Finset.sum_congr rfl fun u _ => by simp [dcoef]
  rw [this, mul_neg_geom_sum]

/-- A function on `ℕ` that is a polynomial on each residue class modulo `b`. -/
def QuasiPoly (b : ℕ) (f : ℕ → K) : Prop :=
  ∃ P : ℕ → Polynomial K, ∀ N, f N = (P (N % b)).eval (N : K)

theorem QuasiPoly.add {b : ℕ} {f g : ℕ → K} (hf : QuasiPoly b f) (hg : QuasiPoly b g) :
    QuasiPoly b fun N => f N + g N := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨fun r => P r + Q r, fun N => by
    change f N + g N = _
    rw [Polynomial.eval_add, hP, hQ]⟩

theorem QuasiPoly.mul {b : ℕ} {f g : ℕ → K} (hf : QuasiPoly b f) (hg : QuasiPoly b g) :
    QuasiPoly b fun N => f N * g N := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨fun r => P r * Q r, fun N => by
    change f N * g N = _
    rw [Polynomial.eval_mul, hP, hQ]⟩

theorem QuasiPoly.poly (b : ℕ) (P : Polynomial K) : QuasiPoly b fun N => P.eval (N : K) :=
  ⟨fun _ => P, fun _ => rfl⟩

theorem QuasiPoly.const (b : ℕ) (c : K) : QuasiPoly b fun _ => c :=
  ⟨fun _ => Polynomial.C c, fun _ => by rw [Polynomial.eval_C]⟩

theorem QuasiPoly.periodic (b : ℕ) (f : ℕ → K) (h : ∀ N, f N = f (N % b)) : QuasiPoly b f :=
  ⟨fun r => Polynomial.C (f r), fun N => by rw [Polynomial.eval_C, ← h]⟩

/-- `(N+1)_j` is a polynomial in `N`. -/
theorem descFactorial_poly (b j : ℕ) :
    QuasiPoly b fun N => (((N + 1).descFactorial j : ℕ) : K) := by
  refine ⟨fun _ => (descPochhammer K j).comp (Polynomial.X + 1), fun N => ?_⟩
  change (((N + 1).descFactorial j : ℕ) : K) = _
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    ← descPochhammer_eval_eq_descFactorial, Nat.cast_add, Nat.cast_one]

/-- For `λ^b = 1` the function `N ↦ (N+1)_j λ^{N+1-j}` is a polynomial on each class modulo `b`. -/
theorem dcoef_quasi {l : K} {b : ℕ} (hb : 0 < b) (hl : l ^ b = 1) (j : ℕ) :
    QuasiPoly b fun N => dcoef l j (N + 1) := by
  have l0 : l ≠ 0 := by
    rintro rfl
    rw [zero_pow hb.ne'] at hl
    exact zero_ne_one hl
  have e : (fun N => dcoef l j (N + 1)) =
      fun N => (((N + 1).descFactorial j : ℕ) : K) * (l ^ (N + 1) * (l ^ j)⁻¹) := by
    funext N
    rw [dcoef]
    rcases lt_or_ge (N + 1) j with h | h
    · rw [Nat.descFactorial_of_lt h, Nat.cast_zero, zero_mul, zero_mul]
    · congr 1
      rw [eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ l0), ← pow_add, Nat.sub_add_cancel h]
  rw [e]
  refine (descFactorial_poly b j).mul ((QuasiPoly.periodic b _ fun N => ?_).mul
    (QuasiPoly.const b _))
  rw [pow_succ, pow_succ, pow_eq_pow_mod N hl]

/-- **The partial sums for a root of unity are polynomials on each residue class.** -/
theorem partialSum_quasi {l : K} {b : ℕ} (hb : 0 < b) (hl : l ^ b = 1) (j : ℕ) :
    QuasiPoly b (partialSum l j) := by
  by_cases h1 : l = 1
  · -- `λ = 1`: `(j+1) ∑_{u ≤ N} (u)_j = (N+1)_{j+1}`
    subst h1
    have nz : ((j + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero j)
    have e : partialSum (1 : K) j = fun N =>
        ((j + 1 : ℕ) : K)⁻¹ * dcoef (1 : K) (j + 1) (N + 1) := by
      funext N
      have h := partialSum_succ (1 : K) j N
      rw [sub_self, zero_mul] at h
      rw [eq_inv_mul_iff_mul_eq₀ nz]
      exact sub_eq_zero.1 h.symm
    rw [e]
    exact (QuasiPoly.const b _).mul (dcoef_quasi hb hl _)
  · have nz : 1 - l ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    induction j with
    | zero =>
      have e : partialSum l 0 = fun N => (1 - l)⁻¹ * (1 + -1 * dcoef l 0 (N + 1)) := by
        funext N
        rw [eq_inv_mul_iff_mul_eq₀ nz, partialSum_base]
        simp [dcoef, sub_eq_add_neg]
      rw [e]
      exact (QuasiPoly.const b _).mul ((QuasiPoly.const b _).add
        ((QuasiPoly.const b _).mul (dcoef_quasi hb hl _)))
    | succ j ih =>
      have e : partialSum l (j + 1) = fun N => (1 - l)⁻¹ *
          ((j + 1 : ℕ) * partialSum l j N + -1 * dcoef l (j + 1) (N + 1)) := by
        funext N
        rw [eq_inv_mul_iff_mul_eq₀ nz, partialSum_succ]
        ring
      rw [e]
      exact (QuasiPoly.const b _).mul (((QuasiPoly.const b _).mul ih).add
        ((QuasiPoly.const b _).mul (dcoef_quasi hb hl _)))

/-! ### The weight -/

variable {S : Alphabet}

/-- A coordinate that is zero or a root of unity. -/
def ZeroOrRoot (l : K) : Prop := l = 0 ∨ ∃ m : ℕ, 0 < m ∧ l ^ m = 1

/-- A common exponent for the coordinates that are roots of unity. -/
theorem exists_exponent {l : S → K} (h : ∀ p, ZeroOrRoot (l p)) :
    ∃ b : ℕ, 0 < b ∧ ∀ p, l p = 0 ∨ l p ^ b = 1 := by
  choose m hm using fun p => show ∃ m : ℕ, 0 < m ∧ (l p = 0 ∨ l p ^ m = 1) by
    rcases h p with z | ⟨m, pos, e⟩
    · exact ⟨1, one_pos, .inl z⟩
    · exact ⟨m, pos, .inr e⟩
  refine ⟨∏ p, m p, Finset.prod_pos fun p _ => (hm p).1, fun p => ?_⟩
  refine (hm p).2.imp id fun e => ?_
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem m (mem_univ p)
  rw [hk, pow_mul, e, one_pow]

/-- **The product of the partial sums is a weight of the form (1.4)**: a polynomial in the `ν_p(n)` that
depends on `n` modulo `M` and on the `ν_p(n)` modulo `b`. -/
theorem exists_weight (hS : PrimeSet S) {l : S → K} (h : ∀ p, ZeroOrRoot (l p)) (j : S → ℕ) :
    ∃ (M b D : ℕ) (w : Weight S M b D), ∀ n, w.seq n =
      if n = 0 then 0 else ∏ p : S, partialSum (l p) (j p) (padicValNat p.val n) := by
  classical
  obtain ⟨b, hb, hl⟩ := exists_exponent h
  let M : ℕ := ∏ p : S, p.val ^ j p
  have hM : 0 < M := Finset.prod_pos fun p _ => pow_pos (hS p p.property).pos _
  have quasi (p : S) : ∃ P : ℕ → Polynomial K, l p ≠ 0 →
      ∀ N, partialSum (l p) (j p) N = (P (N % b)).eval (N : K) := by
    by_cases z : l p = 0
    · exact ⟨fun _ => 0, fun no => absurd z no⟩
    · obtain ⟨P, hP⟩ := partialSum_quasi hb ((hl p).resolve_left z) (j p)
      exact ⟨P, fun _ => hP⟩
  choose P hP using quasi
  let A : Fin M → (S → Fin b) → MvPolynomial S K := fun r τ => ∏ p : S,
    if l p = 0 then MvPolynomial.C (if p.val ^ j p ∣ r.val then ((j p).factorial : K) else 0)
    else Polynomial.aeval (MvPolynomial.X p) (P p (τ p).val)
  refine ⟨M, b, univ.sup fun r => univ.sup fun τ => (A r τ).totalDegree,
    ⟨hM, hb, A, fun r τ => ?_⟩, fun n => ?_⟩
  · exact (Finset.le_sup (f := fun τ => (A r τ).totalDegree) (mem_univ τ)).trans
      (Finset.le_sup (f := fun r => univ.sup fun τ => (A r τ).totalDegree) (mem_univ r))
  · rw [Weight.seq]
    split_ifs with hn
    · rfl
    simp only [A]
    rw [map_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases z : l p = 0
    · rw [ite_eq_left z, MvPolynomial.eval_C, z, partialSum_zero]
      have dv : p.val ^ j p ∣ M := Finset.dvd_prod_of_mem (fun p : S => p.val ^ j p) (mem_univ p)
      have : Fact p.val.Prime := ⟨hS p p.property⟩
      have iff : p.val ^ j p ∣ n % M ↔ j p ≤ padicValNat p.val n := by
        rw [Nat.dvd_mod_iff dv, padicValNat_dvd_iff_le hn]
      simp only [iff]
    · rw [ite_eq_right z, hP p z]
      have e : MvPolynomial.eval (fun g : S => (ν n g : K))
          (Polynomial.aeval (MvPolynomial.X p) (P p (ν n p % b))) =
          (P p (ν n p % b)).eval (ν n p : K) := by
        rw [← MvPolynomial.coe_aeval_eq_eval]
        change MvPolynomial.aeval _ (Polynomial.aeval (MvPolynomial.X p) _) = _
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval]
      exact e

end
end CandidateI.Weights
