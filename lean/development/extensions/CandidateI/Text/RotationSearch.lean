import CandidateI.Printed.RotationInvariants
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Remark 8.2: the choice of the rotations of Lemma 5.8 by a finite linear test

Article I, Remark 8.2 (`eff:remark`): "the choice of rotations in Lemma 5.8 can be made by enumerating finite
tuples and testing directness modulo `I_p`. This is a linear test on the filtered symbols, and the lemma
guarantees termination." Remark 9.15 (4) refers to the same search. This module proves that
the test is a finite linear system, once the symbols of the copies are given over a common denominator, and
that some tuple passes it.

* `polynomial_iff_window`: if `D F = N`, `D(0) = 1`, `deg N ≤ n`, `deg D ≤ m`, then the series `F` is a
  polynomial exactly when its coefficients of total degree in `(n, n + m]` vanish.
* `exists_split`: a denominator `D` with `D(0) = 1` is a product `E D'`, where `E` is `1` at `X_p = 0` and no factor of `D'`
  other than `1`, normalized at the origin, is `1` at `X_p = 0`.
* `fixed_iff_window`: a class with entries `N / (E D')` lies in `I_p` exactly when the coefficients of
  `N / D'` of total degree in `(n, n + deg D']` vanish, where `n` bounds the degrees of the `N`.
* `TestData`, `TestData.Passes`: for a tuple `g_1, …, g_k` and classes `f_1, …, f_r`, symbols of the copies
  `g_i f_j` over a common denominator, and the homogeneous linear system given by these coefficients;
  `system_finite`: the system is finite; `exists_testData`: such symbols exist for every tuple.
* `passes_iff`: for `f_1, …, f_r` independent modulo `I_p`, with span `V`, the system has only the zero
  solution exactly when the sum of the `g_i V` is direct.
* `level_finite`, `search_terminates`: each level `μ_{p^n}` is finite, and a tuple of some level passes.

Not stated: that the symbols of the copies are computed from the given ones; that the factors `E` and `D'` are
computed (they are determined by the denominator, but finding them requires its factorization, which is not a
linear step); a bound for the level at which the search stops; and anything about algorithms as such. The degrees in the test are those of the symbols
of the copies. No external input is used.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base.Operators MvPolynomial
open CandidateI.Printed CandidateI.Printed.Invariants
open scoped Classical

noncomputable section
namespace CandidateI.Text.RotationSearch

variable {S T : Alphabet}

/-! ### The test for one fraction -/

theorem coeff_of_degree_lt {P : MvPolynomial S K} {e : S →₀ ℕ} (h : P.totalDegree < e.degree) : P.coeff e = 0 :=
  coeff_eq_zero_of_totalDegree_lt h

/-- A fraction `N / D`, `D(0) = 1`, `deg N ≤ n`, `deg D ≤ m`, is a polynomial exactly when its coefficients of
total degree in `(n, n + m]` vanish. -/
theorem polynomial_iff_window {D N : MvPolynomial S K} {F : RowRing S} (one : constantCoeff D = 1)
    (eq : (D : RowRing S) * F = N) {n m : ℕ} (hN : N.totalDegree ≤ n) (hD : D.totalDegree ≤ m) :
    (∃ M : MvPolynomial S K, (M : RowRing S) = F) ↔
      ∀ e : S →₀ ℕ, n < e.degree → e.degree ≤ n + m → MvPowerSeries.coeff e F = 0 := by
  constructor
  · rintro ⟨M, rfl⟩ e he -
    have prod : D * M = N := coe_injective S K (by rw [coe_mul, eq])
    rw [coeff_coe]
    by_cases hM : M = 0
    · rw [hM]
      rfl
    have nz : D ≠ 0 := by
      rintro rfl
      rw [map_zero] at one
      exact zero_ne_one one
    have deg := totalDegree_mul_of_isDomain nz hM
    rw [prod] at deg
    exact coeff_of_degree_lt (by omega)
  · intro h
    have all : ∀ d : ℕ, ∀ e : S →₀ ℕ, e.degree = d → n < d → MvPowerSeries.coeff e F = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro e he lt
        by_cases le : d ≤ n + m
        · exact h e (he ▸ lt) (he ▸ le)
        have top : MvPowerSeries.coeff e ((D : RowRing S) * F) = 0 := by
          rw [eq, coeff_coe]
          exact coeff_of_degree_lt (by omega)
        rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single ((0 : S →₀ ℕ), e)] at top
        · rwa [coeff_coe, ← constantCoeff_eq, one, one_mul] at top
        · rintro ⟨a, b⟩ hab ne
          have sum : a + b = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          have deg : a.degree + b.degree = d := by rw [← map_add, sum, he]
          have pos : a.degree ≠ 0 := fun z => ne (by
            have a0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp z
            rw [a0, zero_add] at sum
            rw [a0, sum])
          by_cases big : m < a.degree
          · rw [coeff_coe, coeff_of_degree_lt (hD.trans_lt big), zero_mul]
          · rw [ih b.degree (by omega) b rfl (by omega), mul_zero]
        · exact fun no => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add e)) no
    refine polynomial_of_finite (Finsupp.finite_of_degree_le (σ := S) n).toFinset fun e he => ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at he
    exact all _ e rfl he

/-- No factor of `D` other than `1`, normalized at the origin, is `1` at `X_p = 0`. -/
def Clean (x : S) (D : MvPolynomial S K) : Prop :=
  ∀ P : MvPolynomial S K, P ∣ D → constantCoeff P = 1 → restr x P = 1 → P = 1

theorem exists_split (x : S) (D : MvPolynomial S K) (one : constantCoeff D = 1) :
    ∃ E D' : MvPolynomial S K, D = E * D' ∧ restr x E = 1 ∧ constantCoeff D' = 1 ∧ Clean x D' := by
  induction h : D.totalDegree using Nat.strong_induction_on generalizing D with
  | _ d ih =>
    by_cases clean : Clean x D
    · exact ⟨1, D, (one_mul D).symm, map_one _, one, clean⟩
    simp only [Clean, not_forall] at clean
    obtain ⟨P, ⟨Q, rfl⟩, oneP, resP, ne⟩ := clean
    have oneQ : constantCoeff Q = 1 := by rwa [map_mul, oneP, one_mul] at one
    have nzP : P ≠ 0 := by
      rintro rfl
      rw [map_zero] at oneP
      exact zero_ne_one oneP
    have nzQ : Q ≠ 0 := by
      rintro rfl
      rw [map_zero] at oneQ
      exact zero_ne_one oneQ
    have pos : P.totalDegree ≠ 0 := fun z => ne (by
      rw [totalDegree_eq_zero_iff_eq_C.mp z, ← constantCoeff_eq, oneP, C_1])
    have deg := totalDegree_mul_of_isDomain nzP nzQ
    obtain ⟨E, D', rfl, resE, oneD, clean⟩ := ih Q.totalDegree (by omega) Q oneQ rfl
    exact ⟨P * E, D', (mul_assoc _ _ _).symm, by rw [map_mul, resP, resE, one_mul], oneD, clean⟩

/-- **The test for one class.** A vector with entries `N_Θ / (E D)`, with `E = 1` at `X_p = 0`, `D` clean
and `deg N_Θ ≤ n`, has its class in `I_p` exactly when the coefficients of `E B_Θ = N_Θ / D` of total degree
in `(n, n + deg D]` vanish. -/
theorem fixed_iff_window (hs : PrimeSet S) (x : S) (B : Symbols S T) {E D : MvPolynomial S K}
    {N : Option Label → MvPolynomial S K} (resE : restr x E = 1) (oneD : constantCoeff D = 1)
    (clean : Clean x D) (eq : ∀ Θ, ((E * D : MvPolynomial S K) : RowRing S) * B.1 Θ = N Θ) {n : ℕ}
    (deg : ∀ Θ, (N Θ).totalDegree ≤ n) :
    (∀ g : Rot x.val, rotateClass g (cl (toSeries hs T B)) = cl (toSeries hs T B)) ↔
      ∀ Θ, ∀ e : S →₀ ℕ, n < e.degree → e.degree ≤ n + D.totalDegree →
        MvPowerSeries.coeff e ((E : RowRing S) * B.1 Θ) = 0 := by
  have eq' (Θ : Option Label) : (D : RowRing S) * ((E : RowRing S) * B.1 Θ) = N Θ := by
    rw [← eq, coe_mul, mul_left_comm, mul_assoc]
  rw [(fixed_iff hs x B).2.1]
  refine Iff.trans ?_ (forall_congr' fun Θ => polynomial_iff_window oneD (eq' Θ) (deg Θ) le_rfl)
  constructor
  · intro h Θ
    obtain ⟨A, M, rel, oneA, eqA⟩ := (fixed_iff hs x B).2.2 Θ
    have resA := h Θ A M rel oneA eqA
    have prime : IsRelPrime D A := by
      intro P hD hA
      obtain ⟨Q, hQ⟩ := hD
      have ne : constantCoeff P ≠ 0 := fun z => by
        rw [hQ, map_mul, z, zero_mul] at oneD
        exact zero_ne_one oneD
      have unit : IsUnit (MvPolynomial.C (constantCoeff P)⁻¹ : MvPolynomial S K) :=
        (isUnit_iff_ne_zero.mpr (inv_ne_zero ne)).map MvPolynomial.C
      have norm : constantCoeff (MvPolynomial.C (constantCoeff P)⁻¹ * P) = 1 := by
        rw [map_mul, constantCoeff_C, inv_mul_cancel₀ ne]
      have h1 := clean _ (unit.mul_left_dvd.mpr ⟨Q, hQ⟩) norm
        (restr_of_dvd norm resA (unit.mul_left_dvd.mpr hA))
      exact IsUnit.of_mul_eq_one_right _ h1
    have cross : N Θ * A = D * (E * M) := coe_injective S K (by
      rw [coe_mul, coe_mul, coe_mul, ← eqA, ← eq' Θ]
      ring)
    obtain ⟨Q, hQ⟩ := prime.dvd_of_dvd_mul_right ⟨_, cross⟩
    have nz : (D : RowRing S) ≠ 0 := fun z => by
      have d0 : D = 0 := coe_injective S K (z.trans (coe_zero (σ := S) (R := K)).symm)
      rw [d0, map_zero] at oneD
      exact zero_ne_one oneD
    exact ⟨Q, mul_left_cancel₀ nz (by rw [eq' Θ, hQ, coe_mul])⟩
  · rintro h Θ A M rel oneA eqA
    obtain ⟨Q, hQ⟩ := h Θ
    exact restr_of_dvd oneA resE ((BetaI.Symbols.clears_iff eqA rel).mp ⟨Q, hQ.symm⟩)

/-! ### The test for a tuple of rotations -/

/-- Symbols `C_{ij}` of the copies `g_i f_j`, with entries `N_{ijΘ} / (E D)` over one denominator, `E = 1` at
`X_p = 0` and `D` clean, and a bound `n` for the degrees of the numerators. -/
structure TestData (hs : PrimeSet S) (T : Alphabet) (x : S) {k r : ℕ} (g : Fin k → Rot x.val)
    (f : Fin r → ClassesOn hs T) where
  copy : Fin k → Fin r → Symbols S T
  copy_class : ∀ i j, cl (toSeries hs T (copy i j)) = rotateClass (g i) (f j).1
  E : MvPolynomial S K
  D : MvPolynomial S K
  N : Fin k → Fin r → Option Label → MvPolynomial S K
  restr_E : restr x E = 1
  one_D : constantCoeff D = 1
  clean : Clean x D
  clear : ∀ i j Θ, ((E * D : MvPolynomial S K) : RowRing S) * (copy i j).1 Θ = N i j Θ
  n : ℕ
  degree_N : ∀ i j Θ, (N i j Θ).totalDegree ≤ n

namespace TestData
variable {hs : PrimeSet S} {x : S} {k r : ℕ} {g : Fin k → Rot x.val} {f : Fin r → ClassesOn hs T}

/-- The equations: a seed that occurs in some `C_{ij}` and an exponent of total degree in `(n, n + deg D]`. -/
def Equation (t : TestData hs T x g f) (q : Option Label × (S →₀ ℕ)) : Prop :=
  (∃ i j, q.1 ∈ (t.copy i j).1.support) ∧ t.n < q.2.degree ∧ q.2.degree ≤ t.n + t.D.totalDegree

/-- **The linear test**: the system `∑ c_{ij} [X^e] (E C_{ij,Θ}) = 0`, over the finitely many equations, has
only the zero solution. -/
def Passes (t : TestData hs T x g f) : Prop :=
  ∀ c : Fin k → Fin r → K, (∀ q, t.Equation q →
    ∑ i, ∑ j, c i j * MvPowerSeries.coeff q.2 ((t.E : RowRing S) * (t.copy i j).1 q.1) = 0) → c = 0

theorem system_finite (t : TestData hs T x g f) : {q | t.Equation q}.Finite := by
  refine ((Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (t.copy i j).1.support).finite_toSet.prod
    (Finsupp.finite_of_degree_le (σ := S) (t.n + t.D.totalDegree))).subset ?_
  rintro ⟨Θ, e⟩ ⟨⟨i, j, h⟩, -, le⟩
  refine ⟨?_, le⟩
  simp only [Finset.coe_biUnion, Set.mem_iUnion]
  exact ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), j, Finset.mem_coe.mpr (Finset.mem_univ j), h⟩

/-- `c` solves the system exactly when `∑ c_{ij} g_i f_j` is zero modulo `I_p`. -/
theorem solution_iff (t : TestData hs T x g f) (hp : x.val.Prime) (sub : T ⊆ S) (c : Fin k → Fin r → K) :
    (∀ q, t.Equation q →
      ∑ i, ∑ j, c i j * MvPowerSeries.coeff q.2 ((t.E : RowRing S) * (t.copy i j).1 q.1) = 0) ↔
      ∑ i, ∑ j, c i j • actQuotient hp hs sub x.property (g i) (toQuotient hs T x.val (f j)) = 0 := by
  let B : Symbols S T := ∑ i, ∑ j, c i j • t.copy i j
  have entry (Θ : Option Label) : B.1 Θ = ∑ i, ∑ j, c i j • (t.copy i j).1 Θ := by
    simp only [B, Submodule.coe_sum, Submodule.coe_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply]
  have value (Θ : Option Label) (e : S →₀ ℕ) : MvPowerSeries.coeff e ((t.E : RowRing S) * B.1 Θ) =
      ∑ i, ∑ j, c i j * MvPowerSeries.coeff e ((t.E : RowRing S) * (t.copy i j).1 Θ) := by
    simp only [entry, Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  let b : ClassesOn hs T := ∑ i, ∑ j, c i j • act hp hs sub x.property (g i) (f j)
  have cb : cl (toSeries hs T B) = b.1 := by
    simp only [B, b, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul, t.copy_class]
    rfl
  have quot : ∑ i, ∑ j, c i j • actQuotient hp hs sub x.property (g i) (toQuotient hs T x.val (f j)) =
      toQuotient hs T x.val b := by
    simp only [b, map_sum, map_smul]
    rfl
  have test := fixed_iff_window hs x B (N := fun Θ => ∑ i, ∑ j, c i j • t.N i j Θ) t.restr_E t.one_D t.clean
    (fun Θ => by
      simp only [entry, Finset.mul_sum, mul_smul_comm, t.clear]
      simp only [← coe_smul]
      have sum (A : Fin k → Fin r → MvPolynomial S K) :
          coeToMvPowerSeries.ringHom (∑ i, ∑ j, A i j) = ∑ i, ∑ j, coeToMvPowerSeries.ringHom (A i j) := by
        simp only [map_sum]
      exact (sum fun i j => c i j • t.N i j Θ).symm)
    (n := t.n) (fun Θ => (totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ =>
      (totalDegree_smul_le _ _).trans (t.degree_N i j Θ)))
  rw [quot, cb] at *
  refine Iff.trans ?_ (test.symm.trans (Submodule.Quotient.mk_eq_zero (FixedOn hs T x.val)).symm)
  constructor
  · intro h Θ e lo hi
    rw [value]
    by_cases occ : ∃ i j, Θ ∈ (t.copy i j).1.support
    · exact h (Θ, e) ⟨occ, lo, hi⟩
    · push Not at occ
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Finsupp.notMem_support_iff.mp (occ i j), mul_zero, map_zero, mul_zero]
  · rintro h ⟨Θ, e⟩ ⟨-, lo, hi⟩
    rw [← value]
    exact h Θ e lo hi

end TestData

theorem act_injective {hs : PrimeSet S} {x : S} (hp : x.val.Prime) (sub : T ⊆ S) (g : Rot x.val)
    {y : QuotientOn hs T x.val} (h : actQuotient hp hs sub x.property g y = 0) : y = 0 := by
  refine intoMoving_injective hs T x.val ?_
  have e := intoMoving_act hp hs sub x.property g y
  rw [h, map_zero] at e
  have b := congrArg (rotations x.val g⁻¹) e
  rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at b
  rw [map_zero, ← b]

/-- **The linear test decides directness.** For classes `f_1, …, f_r` independent modulo `I_p`, with span `V`
in `𝒬_T / I_p`, and a tuple `g_1, …, g_k`, the finite linear system has only the zero solution exactly when
the sum of the subspaces `g_i V` is direct. -/
theorem passes_iff {hs : PrimeSet S} {x : S} (hp : x.val.Prime) (sub : T ⊆ S) {k r : ℕ}
    {g : Fin k → Rot x.val} {f : Fin r → ClassesOn hs T}
    (ind : LinearIndependent K fun j => toQuotient hs T x.val (f j)) (t : TestData hs T x g f) :
    t.Passes ↔ iSupIndep fun i => (Submodule.span K (Set.range fun j => toQuotient hs T x.val (f j))).map
      (actQuotient hp hs sub x.property (g i)) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  simp only [TestData.Passes, t.solution_iff hp sub]
  constructor
  · intro h s v hv sum i hi
    have repr (i : Fin k) : ∃ c : Fin r → K, i ∈ s →
        ∑ j, c j • actQuotient hp hs sub x.property (g i) (toQuotient hs T x.val (f j)) = v i := by
      by_cases hi : i ∈ s
      · obtain ⟨y, hy, e⟩ := Submodule.mem_map.mp (hv i hi)
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hy
        exact ⟨c, fun _ => by rw [← e, map_sum]; simp only [map_smul]⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose c hc using repr
    have zero := h (fun i => if i ∈ s then c i else 0) (by
      rw [← sum, ← Finset.sum_subset (Finset.subset_univ s) fun i _ no => by simp [no]]
      exact Finset.sum_congr rfl fun i hi => by rw [← hc i hi]; simp only [hi, ite_true])
    have ci := congrFun zero i
    simp only [hi, ite_true] at ci
    rw [← hc i hi, ci]
    simp
  · intro h c sum
    funext i
    have zi := h Finset.univ (fun i => ∑ j, c i j •
        actQuotient hp hs sub x.property (g i) (toQuotient hs T x.val (f j))) (fun i _ =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩))) sum i (Finset.mem_univ i)
    have z : ∑ j, c i j • toQuotient hs T x.val (f j) = 0 := act_injective hp sub (g i) (by
      rw [map_sum]; simpa only [map_smul] using zi)
    exact funext (Fintype.linearIndependent_iff.mp ind (c i) z)

/-- Finitely many fractions normalized at the origin have a common denominator normalized at the origin. -/
theorem common_denominator {I : Type} [Fintype I] (F : I → RowRing S) (h : ∀ q, ∃ D N : MvPolynomial S K,
    constantCoeff D = 1 ∧ (D : RowRing S) * F q = N) :
    ∃ P : MvPolynomial S K, constantCoeff P = 1 ∧ ∀ q, ∃ N : MvPolynomial S K, (P : RowRing S) * F q = N := by
  choose d a one eq using h
  refine ⟨∏ q, d q, ?_, fun q => ⟨(∏ i ∈ Finset.univ.erase q, d i) * a q, ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_eq_one fun q _ => one q
  · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q), coe_mul, coe_mul, mul_assoc, eq]

/-- Every tuple has test data. -/
theorem exists_testData {hs : PrimeSet S} {x : S} (hp : x.val.Prime) (sub : T ⊆ S) {k r : ℕ}
    (g : Fin k → Rot x.val) (f : Fin r → ClassesOn hs T) : Nonempty (TestData hs T x g f) := by
  have mem (i : Fin k) (j : Fin r) := mem_classesOn.mp (rotate_mem hp hs sub x.property (g i) (f j).2)
  choose C _ hC using mem
  obtain ⟨P, oneP, hP⟩ := common_denominator
    (fun q : Σ q : Fin k × Fin r, ((C q.1 q.2).1.support : Labels) => (C q.1.1 q.1.2).1 q.2.1) fun q => by
      obtain ⟨D, N, one, -, eq⟩ := (C q.1.1 q.1.2).2 q.2.1
      exact ⟨D, N, one, eq⟩
  have num (i : Fin k) (j : Fin r) (Θ : Option Label) :
      ∃ N : MvPolynomial S K, (P : RowRing S) * (C i j).1 Θ = N ∧ (Θ ∉ (C i j).1.support → N = 0) := by
    by_cases h : Θ ∈ (C i j).1.support
    · obtain ⟨N, hN⟩ := hP ⟨(i, j), ⟨Θ, h⟩⟩
      exact ⟨N, hN, fun no => absurd h no⟩
    · exact ⟨0, by rw [Finsupp.notMem_support_iff.mp h, mul_zero, coe_zero], fun _ => rfl⟩
  choose N hN zero using num
  obtain ⟨E, D, split, resE, oneD, clean⟩ := exists_split x P oneP
  let b (i : Fin k) (j : Fin r) : ℕ := (C i j).1.support.sup fun Θ => (N i j Θ).totalDegree
  refine ⟨⟨C, hC, E, D, N, resE, oneD, clean, fun i j Θ => split ▸ hN i j Θ,
    Finset.univ.sup fun i => Finset.univ.sup (b i), fun i j Θ => ?_⟩⟩
  by_cases h : Θ ∈ (C i j).1.support
  · exact (Finset.le_sup (f := fun Θ => (N i j Θ).totalDegree) h).trans
      ((Finset.le_sup (f := b i) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun i => Finset.univ.sup (b i)) (Finset.mem_univ i)))
  · rw [zero i j Θ h, totalDegree_zero]
    exact Nat.zero_le _

/-- Each level `{ξ : ξ^{p^n} = 1}` of `Γ` is finite, so there are finitely many tuples of each level. -/
theorem level_finite {p : ℕ} (hp : p.Prime) (n : ℕ) : {g : Rot p | g ^ p ^ n = 1}.Finite := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have roots : Finite (rootsOfUnity (p ^ n) K) := inferInstance
  have fin : ((rootsOfUnity (p ^ n) K : Subgroup Kˣ) : Set Kˣ).Finite := @Set.toFinite _ _ roots
  refine Set.Finite.of_finite_image (fin.subset ?_) (Subtype.val_injective.injOn (s := _))
  rintro _ ⟨g, hg, rfl⟩
  exact (mem_rootsOfUnity _ _).mpr (congrArg Subtype.val hg)

/-- **The search of Remark 8.2 terminates.** For classes independent modulo `I_p`, `p ∈ T ⊆ S`, and `k ≥ 1`,
there are a level `n` and a tuple `g_1 = 1, g_2, …, g_k` in `μ_{p^n}` that passes the linear test, for any
choice of the symbols of the copies. With `level_finite`, the enumeration of the tuples level by level stops. -/
theorem search_terminates {hs : PrimeSet S} {x : S} (hp : x.val.Prime) (sub : T ⊆ S) (pT : x.val ∈ T)
    {k r : ℕ} (hk : 0 < k) (f : Fin r → ClassesOn hs T)
    (ind : LinearIndependent K fun j => toQuotient hs T x.val (f j)) :
    ∃ (n : ℕ) (g : Fin k → Rot x.val), g ⟨0, hk⟩ = 1 ∧ (∀ i, g i ^ x.val ^ n = 1) ∧
      ∀ t : TestData hs T x g f, t.Passes := by
  let V := Submodule.span K (Set.range fun j => toQuotient hs T x.val (f j))
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
  obtain ⟨g, one, dir⟩ := rotated_copies_inside hp hs sub pT V hk
  choose m hm using fun i => (g i).property
  refine ⟨Finset.univ.sup m, g, one, fun i => ?_, fun t => (passes_iff hp sub ind t).mpr dir⟩
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := m) (Finset.mem_univ i))
  rw [ha, pow_add, pow_mul, show g i ^ x.val ^ m i = 1 from Subtype.ext (hm i), one_pow]

end CandidateI.Text.RotationSearch
