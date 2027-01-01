import CandidateI.Printed.Geometric
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Weights on operator polynomials, for Lemma 5.3

Auxiliary facts for the proof of Lemma 5.3 in `CandidateI.Printed.EdgeDetection`. The monomial `X^m` has
weight `wt w m = ∑_q m_q w_q`, a real number.

* `exists_top`: the largest weights of two factors add, also after a second selection by the exponent of
  one variable;
* `exists_elimination`: for `P` irreducible and `P ∤ N`, the ideal `(N, P)` contains a nonzero polynomial
  without the variable `X_p`;
* `dvd_of_low`, `uniform_low`: a polynomial congruent modulo `P` to polynomials of arbitrarily negative
  weight is divisible by `P`, and for polynomials of bounded degree one negative weight suffices.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial
open scoped Classical

noncomputable section
namespace CandidateI.Printed.Slopes

variable {S : Alphabet}

/-- The weight `∑_q m_q w_q` of an exponent. -/
def wt (w : S → ℝ) (m : S →₀ ℕ) : ℝ := ∑ q, (m q : ℝ) * w q

theorem wt_add (w : S → ℝ) (m m' : S →₀ ℕ) : wt w (m + m') = wt w m + wt w m' := by
  simp only [wt, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem wt_zero (w : S → ℝ) : wt w 0 = 0 := by simp [wt]

theorem zero_coeff (m : S →₀ ℕ) : (0 : MvPolynomial S K).coeff m = 0 := rfl

theorem add_coeff (P Q : MvPolynomial S K) (m : S →₀ ℕ) : (P + Q).coeff m = P.coeff m + Q.coeff m := rfl

/-- The part of `A` of weight `a`. -/
def part (w : S → ℝ) (a : ℝ) (A : MvPolynomial S K) : MvPolynomial S K :=
  ∑ m ∈ A.support.filter (fun m => wt w m = a), monomial m (A.coeff m)

theorem coeff_part (w : S → ℝ) (a : ℝ) (A : MvPolynomial S K) (m : S →₀ ℕ) :
    (part w a A).coeff m = if wt w m = a then A.coeff m else 0 := by
  rw [part, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : wt w m = a
  · rw [ite_eq_left h]
    split_ifs with h'
    · rfl
    · exact (notMem_support_iff.mp fun hm => h' (Finset.mem_filter.mpr ⟨hm, h⟩)).symm
  · rw [ite_eq_right h]
    split_ifs with h'
    · exact absurd (Finset.mem_filter.mp h').2 h
    · rfl

theorem coeff_part_mul {w : S → ℝ} {A B : MvPolynomial S K} {a b : ℝ}
    (hA : ∀ m ∈ A.support, wt w m ≤ a) (hB : ∀ m ∈ B.support, wt w m ≤ b) {m : S →₀ ℕ}
    (hm : wt w m = a + b) : (A * B).coeff m = (part w a A * part w b B).coeff m := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨u, v⟩ huv => ?_
  have e : u + v = m := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  change A.coeff u * B.coeff v = (part w a A).coeff u * (part w b B).coeff v
  rw [coeff_part, coeff_part]
  have sum : wt w u + wt w v = a + b := by rw [← wt_add, e, hm]
  by_cases hu : A.coeff u = 0
  · simp [hu]
  by_cases hv : B.coeff v = 0
  · simp [hv]
  have h1 := hA u (mem_support_iff.mpr hu)
  have h2 := hB v (mem_support_iff.mpr hv)
  rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]

theorem wt_of_part_mul {w : S → ℝ} {A B : MvPolynomial S K} {a b : ℝ} {m : S →₀ ℕ}
    (h : (part w a A * part w b B).coeff m ≠ 0) : wt w m = a + b := by
  rw [coeff_mul] at h
  obtain ⟨⟨u, v⟩, huv, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hu : wt w u = a := by
    by_contra bad
    exact left_ne_zero_of_mul ne ((coeff_part w a A u).trans (ite_eq_right bad))
  have hv : wt w v = b := by
    by_contra bad
    exact right_ne_zero_of_mul ne ((coeff_part w b B v).trans (ite_eq_right bad))
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp huv, wt_add, hu, hv]

/-- The largest weights add, and among the monomials of largest weight the exponent of `X_p` adds. -/
theorem exists_top (w : S → ℝ) (p : S) {A B : MvPolynomial S K} (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ m, (A * B).coeff m ≠ 0 ∧ (∀ u ∈ A.support, ∀ v ∈ B.support, wt w u + wt w v ≤ wt w m) ∧
      ∀ u ∈ A.support, (∀ u' ∈ A.support, wt w u' ≤ wt w u) → u p ≤ m p := by
  obtain ⟨a, ha, maxA⟩ := A.support.exists_max_image (wt w) (support_nonempty.mpr hA)
  obtain ⟨b, hb, maxB⟩ := B.support.exists_max_image (wt w) (support_nonempty.mpr hB)
  have nA : part w (wt w a) A ≠ 0 := by
    intro z
    have := coeff_part w (wt w a) A a
    rw [z, zero_coeff, ite_eq_left rfl] at this
    exact mem_support_iff.mp ha this.symm
  have nB : part w (wt w b) B ≠ 0 := by
    intro z
    have := coeff_part w (wt w b) B b
    rw [z, zero_coeff, ite_eq_left rfl] at this
    exact mem_support_iff.mp hb this.symm
  obtain ⟨m, hm, sup⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr (mul_ne_zero nA nB))
    (fun m => m p)
  have wm := wt_of_part_mul (mem_support_iff.mp hm)
  refine ⟨m, ?_, fun u hu v hv => ?_, fun u hu maxU => ?_⟩
  · rw [coeff_part_mul maxA maxB wm]
    exact mem_support_iff.mp hm
  · rw [wm]
    exact add_le_add (maxA u hu) (maxB v hv)
  · have hu' : u ∈ (part w (wt w a) A).support := by
      rw [mem_support_iff, coeff_part, ite_eq_left (le_antisymm (maxA u hu) (maxU a ha))]
      exact mem_support_iff.mp hu
    have h1 := monomial_le_degreeOf p hu'
    have h2 : degreeOf p (part w (wt w a) A * part w (wt w b) B) = m p := by
      rw [degreeOf_eq_sup]
      exact sup
    rw [degreeOf_mul_eq nA nB] at h2
    omega

/-- In a domain `B` where `π P = 0`, every nonzero `π N` divides the image of a nonzero polynomial
in the variables other than `X_p`. -/
theorem exists_eliminant {B : Type} [CommRing B] [IsDomain B] (π : MvPolynomial S K →+* B)
    {P N : MvPolynomial S K} (hP : P ≠ 0) (zero : π P = 0) (p : S) (nN : π N ≠ 0) :
    ∃ r : MvPolynomial {q : S // q ≠ p} K, r ≠ 0 ∧ π N ∣ π (rename Subtype.val r) := by
  let A₀ := MvPolynomial {q : S // q ≠ p} K
  let ρ : A₀ →+* B := π.comp (rename Subtype.val : A₀ →ₐ[K] MvPolynomial S K).toRingHom
  let _ : Algebra A₀ B := ρ.toAlgebra
  let e : MvPolynomial S K ≃ₐ[K] Polynomial A₀ :=
    (renameEquiv K (Equiv.optionSubtypeNe p).symm).trans (optionEquivLeft K _)
  have eC (c : K) : e (C c) = Polynomial.C (C c) := by
    change optionEquivLeft K _ (rename _ (C c)) = _
    rw [rename_C, optionEquivLeft_C]
  have eX : e (X p) = Polynomial.X := by
    change optionEquivLeft K _ (rename _ (X p)) = _
    rw [rename_X, Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none]
  have eX' (i : S) (hi : i ≠ p) : e (X i) = Polynomial.C (X ⟨i, hi⟩) := by
    change optionEquivLeft K _ (rename _ (X i)) = _
    rw [rename_X, Equiv.optionSubtypeNe_symm_of_ne hi, optionEquivLeft_X_some]
  have alg_eq (a : A₀) : algebraMap A₀ B a = π (rename Subtype.val a) := rfl
  have evaluate (M : MvPolynomial S K) : Polynomial.aeval (π (X p)) (e M) = π M := by
    have hom : (Polynomial.aeval (R := A₀) (π (X p))).toRingHom.comp (e : MvPolynomial S K →+* Polynomial A₀)
        = π := by
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · change Polynomial.aeval (π (X p)) (e (C c)) = π (C c)
        rw [eC, Polynomial.aeval_C, alg_eq, rename_C]
      · change Polynomial.aeval (π (X p)) (e (X i)) = π (X i)
        by_cases hi : i = p
        · rw [hi, eX, Polynomial.aeval_X]
        · rw [eX' i hi, Polynomial.aeval_C, alg_eq, rename_X]
    exact RingHom.congr_fun hom M
  have algX : IsAlgebraic A₀ (π (X p)) :=
    ⟨e P, fun z => hP (e.injective (z.trans (map_zero e).symm)), by rw [evaluate, zero]⟩
  have algN : IsAlgebraic A₀ (π N) := by
    rw [← evaluate N]
    induction e N using Polynomial.induction_on' with
    | add q r hq hr =>
      rw [map_add]
      exact hq.add hr
    | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (isAlgebraic_algebraMap a).mul (algX.pow n)
  exact algN.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero nN)

/-- The quotient by a prime element. -/
theorem exists_domain {R : Type} [CommRing R] {P : R} (hP : Prime P) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (π : R →+* B),
      Function.Surjective π ∧ ∀ M, π M = 0 ↔ P ∣ M := by
  have prime : (Ideal.span {P}).IsPrime := (Ideal.span_singleton_prime hP.ne_zero).mpr hP
  exact ⟨R ⧸ Ideal.span {P}, inferInstance, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.mk_surjective,
    fun M => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton⟩

/-- `exists_elimination` with the domain `K[X_S]/(P)` given by a surjection with kernel `(P)`. -/
theorem elimination_of_quotient {B : Type} [CommRing B] [IsDomain B] (π : MvPolynomial S K →+* B)
    (surj : Function.Surjective π) {P N : MvPolynomial S K} (ker : ∀ M, π M = 0 ↔ P ∣ M) (hP : P ≠ 0)
    (p : S) (h : ¬P ∣ N) :
    ∃ R A C : MvPolynomial S K, R ≠ 0 ∧ (∀ m, R.coeff m ≠ 0 → m p = 0) ∧ R = A * N + C * P := by
  obtain ⟨r, r0, a, ha⟩ := exists_eliminant π hP ((ker P).mpr dvd_rfl) p fun z => h ((ker N).mp z)
  obtain ⟨A, rfl⟩ := surj a
  have mem : π (rename Subtype.val r - A * N) = 0 := by
    rw [map_sub, map_mul, ha, sub_eq_zero]
    exact mul_comm _ _
  obtain ⟨C', hC⟩ := (ker _).mp mem
  refine ⟨rename Subtype.val r, A, C', fun z => r0
    (rename_injective _ Subtype.val_injective (z.trans (map_zero _).symm)), fun m hm => ?_, ?_⟩
  · obtain ⟨u, hu, _⟩ := coeff_rename_ne_zero _ _ _ hm
    rw [← hu]
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨q, hq⟩
    exact q.2 hq
  · linear_combination hC

/-- For `P` irreducible and `P ∤ N` the ideal `(N, P)` contains a nonzero polynomial in the other
variables. -/
theorem exists_elimination {P N : MvPolynomial S K} (hP : Irreducible P) (p : S) (h : ¬P ∣ N) :
    ∃ R A C : MvPolynomial S K, R ≠ 0 ∧ (∀ m, R.coeff m ≠ 0 → m p = 0) ∧ R = A * N + C * P := by
  have prime : Prime P := hP.prime
  obtain ⟨B, _, _, π, surj, ker⟩ := exists_domain prime
  exact elimination_of_quotient π surj ker hP.ne_zero p h

/-- The polynomials congruent modulo `P` to a polynomial whose weights are at most `-t`. -/
def low (P : MvPolynomial S K) (w : S → ℝ) (t : ℝ) : Submodule K (MvPolynomial S K) where
  carrier := {N | ∃ E Q, N = E + P * Q ∧ ∀ m, E.coeff m ≠ 0 → wt w m ≤ -t}
  zero_mem' := ⟨0, 0, by simp, fun m h => absurd (zero_coeff m) h⟩
  add_mem' := by
    rintro _ _ ⟨E, Q, rfl, hE⟩ ⟨E', Q', rfl, hE'⟩
    refine ⟨E + E', Q + Q', by ring, fun m h => ?_⟩
    by_cases z : E.coeff m = 0
    · refine hE' m fun z' => h ?_
      rw [add_coeff, z, z', add_zero]
    · exact hE m z
  smul_mem' := by
    rintro c _ ⟨E, Q, rfl, hE⟩
    refine ⟨c • E, c • Q, by rw [smul_add, mul_smul_comm], fun m h => hE m fun z => h ?_⟩
    rw [coeff_smul, z, smul_zero]

theorem low_antitone (P : MvPolynomial S K) (w : S → ℝ) {t t' : ℝ} (h : t ≤ t') :
    low P w t' ≤ low P w t := by
  rintro _ ⟨E, Q, rfl, hE⟩
  exact ⟨E, Q, rfl, fun m hm => (hE m hm).trans (neg_le_neg h)⟩

/-- Weights of the first factor of a product with nonzero constant terms. -/
theorem factor_slope {w : S → ℝ} (p : S) {A B : MvPolynomial S K} (hA : A ≠ 0) (hB : B.coeff 0 ≠ 0)
    (slope : ∀ m ∈ (A * B).support, wt w m ≤ 0) : ∀ m ∈ A.support, wt w m ≤ 0 := by
  intro m hm
  obtain ⟨t, ht, top, _⟩ := exists_top w p hA (B := B) (by rintro rfl; exact hB (zero_coeff 0))
  have h1 := top m hm 0 (mem_support_iff.mpr hB)
  have h2 := slope t (mem_support_iff.mpr ht)
  rw [wt_zero, add_zero] at h1
  exact h1.trans h2

/-- A polynomial congruent modulo `P` to polynomials of arbitrarily negative weight is divisible by `P`.
Here `P` is irreducible, its weights are at most zero, and weight zero is attained at a monomial containing
`X_p`; the other variables have nonnegative weights. -/
theorem dvd_of_low {P N : MvPolynomial S K} (hP : Irreducible P) {w : S → ℝ} (p : S)
    (hw : ∀ q ≠ p, 0 ≤ w q) (slope : ∀ m ∈ P.support, wt w m ≤ 0) {m₀ : S →₀ ℕ}
    (h₀ : m₀ ∈ P.support) (w₀ : wt w m₀ = 0) (pos : 0 < m₀ p) (h : ∀ t : ℕ, N ∈ low P w t) :
    P ∣ N := by
  by_contra nd
  obtain ⟨R, A, C', R0, noX, eq⟩ := exists_elimination hP p nd
  obtain ⟨t, ht⟩ := exists_nat_gt (∑ m ∈ A.support, |wt w m|)
  obtain ⟨E, Q, hN, hE⟩ := h t
  have small (m : S →₀ ℕ) (hm : (A * E).coeff m ≠ 0) : wt w m < 0 := by
    rw [coeff_mul] at hm
    obtain ⟨⟨u, v⟩, huv, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hu : wt w u ≤ ∑ m ∈ A.support, |wt w m| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun m => |wt w m|) (fun _ _ => abs_nonneg _)
        (mem_support_iff.mpr (left_ne_zero_of_mul ne)))
    have hv := hE v (right_ne_zero_of_mul ne)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp huv, wt_add]
    linarith
  have eq' : R = A * E + P * (A * Q + C') := by rw [eq, hN]; ring
  have large (m : S →₀ ℕ) (hm : R.coeff m ≠ 0) : 0 ≤ wt w m := by
    refine Finset.sum_nonneg fun q _ => ?_
    by_cases hq : q = p
    · rw [hq, noX m hm, Nat.cast_zero, zero_mul]
    · exact mul_nonneg (Nat.cast_nonneg _) (hw q hq)
  have split (m : S →₀ ℕ) : R.coeff m = (A * E).coeff m + (P * (A * Q + C')).coeff m := by
    rw [← add_coeff, ← eq']
  have transfer (m : S →₀ ℕ) (hm : 0 ≤ wt w m) : R.coeff m = (P * (A * Q + C')).coeff m := by
    have z : (A * E).coeff m = 0 := by
      by_contra ne
      exact absurd (small m ne) (not_lt.mpr hm)
    rw [split m, z, zero_add]
  obtain ⟨r, hr⟩ := support_nonempty.mpr R0
  rw [mem_support_iff] at hr
  have hr' := hr
  rw [transfer r (large r hr)] at hr'
  have Q0 : A * Q + C' ≠ 0 := by
    intro z
    rw [z, mul_zero, zero_coeff] at hr'
    exact hr' rfl
  obtain ⟨m, hm, top, second⟩ := exists_top w p hP.ne_zero Q0
  have wm : 0 ≤ wt w m := by
    rw [coeff_mul] at hr'
    obtain ⟨⟨u, v⟩, huv, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr'
    have le := top u (mem_support_iff.mpr (left_ne_zero_of_mul ne)) v
      (mem_support_iff.mpr (right_ne_zero_of_mul ne))
    rw [← wt_add, Finset.HasAntidiagonal.mem_antidiagonal.mp huv] at le
    exact (large r hr).trans le
  have px := second m₀ h₀ fun u hu => (slope u hu).trans w₀.ge
  have := noX m (by rw [transfer m wm]; exact hm)
  omega

/-- A decreasing sequence of subspaces stabilizes inside a finite-dimensional subspace. -/
theorem stabilizes {W : Type} [AddCommGroup W] [Module K W] (E : Submodule K W) [Module.Finite K E]
    (F : ℕ → Submodule K W) (anti : Antitone F) :
    ∃ n, ∀ t, n ≤ t → ∀ N ∈ E, N ∈ F n → N ∈ F t := by
  let f : ℕ →o (Submodule K E)ᵒᵈ :=
    ⟨fun t => OrderDual.toDual ((F t).comap E.subtype), fun t t' h =>
      OrderDual.toDual_le_toDual.mpr (Submodule.comap_mono (anti h))⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
  refine ⟨n, fun t le N hN mem => ?_⟩
  have e : (F n).comap E.subtype = (F t).comap E.subtype := OrderDual.toDual.injective (hn t le)
  have : (⟨N, hN⟩ : E) ∈ (F n).comap E.subtype := mem
  rw [e] at this
  exact this

/-- For polynomials of degree at most `δ`, one weight suffices in `dvd_of_low`. -/
theorem uniform_low {P : MvPolynomial S K} (hP : Irreducible P) {w : S → ℝ} (p : S)
    (hw : ∀ q ≠ p, 0 ≤ w q) (slope : ∀ m ∈ P.support, wt w m ≤ 0) {m₀ : S →₀ ℕ}
    (h₀ : m₀ ∈ P.support) (w₀ : wt w m₀ = 0) (pos : 0 < m₀ p) (δ : ℕ) :
    ∃ t : ℕ, ∀ N : MvPolynomial S K, N.totalDegree ≤ δ → N ∈ low P w t → P ∣ N := by
  obtain ⟨n, hn⟩ := stabilizes (restrictTotalDegree S K δ) (fun t : ℕ => low P w t)
    fun t t' h => low_antitone P w (Nat.cast_le.mpr h)
  refine ⟨n, fun N hN mem => dvd_of_low hP p hw slope h₀ w₀ pos fun t => ?_⟩
  rcases le_total t n with le | le
  · exact low_antitone P w (Nat.cast_le.mpr le) mem
  · exact hn t le N ((mem_restrictTotalDegree _ _ _).mpr hN) mem

end CandidateI.Printed.Slopes
