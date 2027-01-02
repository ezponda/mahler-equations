import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Printed.Geometric
import CandidateI.Printed.Cover
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Order.Partition.Finpartition

/-!
# Remark 6.4 (`covercost`): covers from partitions of the denominator

Article I, Section 6.4 (`cover.tex`). The entries of a list are written over the
denominator `D = ∏_ℓ f_ℓ^{m_ℓ}`, with `f_ℓ(0) = 1` and numerators `N_ij`. For a block `Q` of factors,
`D_Q = ∏_{ℓ ∈ Q} f_ℓ^{m_ℓ}` and

`b_p(Q) = min_{ℓ ∈ Q, 0 ≠ a ∈ supp f_ℓ} a_p log p / ∑_q a_q log q`, `w(Q) = 1 - ∑_p b_p(Q)`.

* `entry_split`: if `N_ij ∈ (D/D_Q : Q ∈ blocks)`, each entry is a sum of fractions with denominators
  `D_Q`.
* `partition_cover`: all limiting directions of the support lie in the regions `x ≥ b(Q)`.
* `partition_values`: Theorem 6.3 applies when `∑_{Q ∈ blocks} w(Q) < 1`.
* `blockShare_vertices`: the nonzero vertices of the Newton polytopes give the same `b_p(Q)`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto MvPolynomial Filter Topology
open I4Base.Operators (action)
open CandidateI.Thin CandidateI.Thin.TraceTest
open CandidateI.Thin.Final (listSupport limitingSupport idealForms limitingSupport_eq)
open scoped Classical

noncomputable section
namespace CandidateI.Printed

variable {S : Alphabet} {L : Labels} {I κ : Type}

/-- The share `a_p log p / ∑_q a_q log q` of the prime `p` in the exponent vector `a`. -/
def share (a : S →₀ ℕ) (p : S) : ℝ :=
  (a p : ℝ) * Real.log ((p : ℕ) : ℝ) / ∑ q : S, (a q : ℝ) * Real.log ((q : ℕ) : ℝ)

/-- The shares of `p` in the nonzero exponents of the factors of the block `Q`. -/
def shares (f : κ → MvPolynomial S K) (Q : Finset κ) (p : S) : Set ℝ :=
  {x | ∃ ℓ ∈ Q, ∃ a ∈ (f ℓ).support, a ≠ 0 ∧ x = share a p}

/-- `b_p(Q)`, the least share of `p` among the nonzero exponents of the factors of `Q`. -/
def blockShare (f : κ → MvPolynomial S K) (Q : Finset κ) (p : S) : ℝ := sInf (shares f Q p)

theorem Lg_pos (hS : PrimeSet S) {a : S →₀ ℕ} (h : a ≠ 0) : 0 < Lg a := by
  obtain ⟨p, hp⟩ := Finsupp.ne_iff.mp h
  have lp : 0 < Real.log ((p : ℕ) : ℝ) := Fam.prime_pos (fun ℓ h => hS ℓ h) p
  have ap : (0 : ℝ) < a p := by exact_mod_cast Nat.pos_of_ne_zero hp
  exact (mul_pos ap lp).trans_le (term_le_Lg a p)

theorem share_eq (a : S →₀ ℕ) (p : S) :
    share a p = (a p : ℝ) * Real.log ((p : ℕ) : ℝ) / Lg a := rfl

theorem share_nonneg (a : S →₀ ℕ) (p : S) : 0 ≤ share a p :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg' p))
    (Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (log_nonneg' q))

theorem share_sum (hS : PrimeSet S) {a : S →₀ ℕ} (h : a ≠ 0) : ∑ p, share a p = 1 := by
  simp only [share]
  rw [← Finset.sum_div]
  exact div_self (Lg_pos hS h).ne'

theorem shares_finite (f : κ → MvPolynomial S K) (Q : Finset κ) (p : S) :
    (shares f Q p).Finite := by
  refine (Q.finite_toSet.biUnion fun ℓ _ =>
    ((f ℓ).support.finite_toSet.image fun a => share a p)).subset ?_
  rintro _ ⟨ℓ, hℓ, a, ha, -, rfl⟩
  exact Set.mem_biUnion hℓ ⟨a, ha, rfl⟩

/-- When some factor of the block is not constant, `b_p(Q)` is the printed minimum. -/
theorem blockShare_isLeast (f : κ → MvPolynomial S K) (Q : Finset κ) (p : S)
    (h : ∃ ℓ ∈ Q, ∃ a ∈ (f ℓ).support, a ≠ 0) :
    IsLeast (shares f Q p) (blockShare f Q p) := by
  obtain ⟨ℓ, hℓ, a, ha, nz⟩ := h
  have ne : (shares f Q p).Nonempty := ⟨_, ℓ, hℓ, a, ha, nz, rfl⟩
  exact ⟨ne.csInf_mem (shares_finite f Q p), fun x hx => csInf_le (shares_finite f Q p).bddBelow hx⟩

theorem blockShare_nonneg (f : κ → MvPolynomial S K) (Q : Finset κ) (p : S) :
    0 ≤ blockShare f Q p :=
  Real.sInf_nonneg (by rintro _ ⟨_, _, a, _, _, rfl⟩; exact share_nonneg a p)

theorem blockShare_le {f : κ → MvPolynomial S K} {Q : Finset κ} {ℓ : κ} (hℓ : ℓ ∈ Q)
    {a : S →₀ ℕ} (ha : a ∈ (f ℓ).support) (nz : a ≠ 0) (p : S) : blockShare f Q p ≤ share a p :=
  csInf_le (shares_finite f Q p).bddBelow ⟨ℓ, hℓ, a, ha, nz, rfl⟩

theorem blockShare_sum (hS : PrimeSet S) (f : κ → MvPolynomial S K) (Q : Finset κ) :
    ∑ p, blockShare f Q p ≤ 1 := by
  by_cases h : ∃ ℓ ∈ Q, ∃ a ∈ (f ℓ).support, a ≠ 0
  · obtain ⟨ℓ, hℓ, a, ha, nz⟩ := h
    rw [← share_sum hS nz]
    exact Finset.sum_le_sum fun p _ => blockShare_le hℓ ha nz p
  · have empty : ∀ p, shares f Q p = ∅ := by
      intro p
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro _ ⟨ℓ, hℓ, a, ha, nz, -⟩
      exact h ⟨ℓ, hℓ, a, ha, nz⟩
    simp only [blockShare, empty, Real.sInf_empty, Finset.sum_const_zero]
    exact zero_le_one

/-! ### The expansion of `1 / D_Q` -/

/-- The exponents of the factors of `Q`, with sums. -/
def blockMonoid (f : κ → MvPolynomial S K) (Q : Finset κ) : AddSubmonoid (S →₀ ℕ) :=
  AddSubmonoid.closure {a | ∃ ℓ ∈ Q, a ∈ (f ℓ).support}

/-- "Its normalized vector of logarithmic prime shares is a convex combination of theirs": every sum
of exponents of the factors of `Q` has share of `p` at least `b_p(Q)`. -/
theorem blockMonoid_share (hS : PrimeSet S) (f : κ → MvPolynomial S K) (Q : Finset κ) (p : S)
    {a : S →₀ ℕ} (h : a ∈ blockMonoid f Q) :
    blockShare f Q p * Lg a ≤ (a p : ℝ) * Real.log ((p : ℕ) : ℝ) := by
  induction h using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨ℓ, hℓ, ha⟩ := ha
    by_cases z : a = 0
    · subst z
      simp [Lg]
    · have le := blockShare_le hℓ ha z p
      rwa [share_eq, le_div_iff₀ (Lg_pos hS z)] at le
  | zero => simp [Lg]
  | add a b _ _ ha hb =>
    have e : Lg (a + b) = Lg a + Lg b := by
      simp only [Lg, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    rw [e, Finsupp.add_apply]
    push_cast
    linarith

/-- `D_Q = ∏_{ℓ ∈ Q} f_ℓ^{m_ℓ}`. -/
def blockProd (f : κ → MvPolynomial S K) (m : κ → ℕ) (Q : Finset κ) : MvPolynomial S K :=
  ∏ ℓ ∈ Q, f ℓ ^ m ℓ

theorem coe_blockProd (f : κ → MvPolynomial S K) (m : κ → ℕ) (Q : Finset κ) :
    (blockProd f m Q : RowRing S) = ∏ ℓ ∈ Q, (f ℓ : RowRing S) ^ m ℓ := by
  change coeToMvPowerSeries.ringHom (∏ ℓ ∈ Q, f ℓ ^ m ℓ) = _
  rw [map_prod]
  simp only [map_pow, coeToMvPowerSeries.ringHom_apply]

theorem constant_blockProd {f : κ → MvPolynomial S K} (unit : ∀ ℓ, constantCoeff (f ℓ) = 1)
    (m : κ → ℕ) (Q : Finset κ) : constantCoeff (blockProd f m Q) = 1 := by
  rw [blockProd, map_prod, Finset.prod_eq_one]
  intro ℓ _
  rw [map_pow, unit, one_pow]

theorem coeff_zero_coe (P : MvPolynomial S K) :
    MvPowerSeries.coeff 0 (P : RowRing S) = constantCoeff P := by
  rw [coeff_coe, constantCoeff_eq]

theorem exists_block_inverse {f : κ → MvPolynomial S K} (unit : ∀ ℓ, constantCoeff (f ℓ) = 1)
    (m : κ → ℕ) (Q : Finset κ) : ∃ G : RowRing S, (blockProd f m Q : RowRing S) * G = 1 := by
  have h : IsUnit (blockProd f m Q : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_coe, constant_blockProd unit]
    exact isUnit_one
  exact h.exists_right_inv

theorem blockProd_supported (f : κ → MvPolynomial S K) (m : κ → ℕ) (Q : Finset κ) :
    SupportedIn (blockMonoid f Q) (blockProd f m Q : RowRing S) := by
  rw [coe_blockProd]
  refine support_prod _ _ fun ℓ hℓ => support_pow ?_ _
  intro a ha
  rw [coeff_coe] at ha
  exact AddSubmonoid.subset_closure ⟨ℓ, hℓ, mem_support_iff.mpr ha⟩

section Partition
variable [Fintype κ] [DecidableEq κ]

/-- "Then each entry is a sum of fractions with denominators `D_Q`, `Q ∈ blocks`." If `D C = N` with
`N` in the ideal generated by the products `D/D_Q`, then `C = ∑_Q C_Q` with `D_Q C_Q = g_Q` a
polynomial. -/
theorem entry_split {f : κ → MvPolynomial S K} (unit : ∀ ℓ, constantCoeff (f ℓ) = 1)
    (m : κ → ℕ) (blocks : Finpartition (Finset.univ : Finset κ)) {N : MvPolynomial S K}
    (test : N ∈ Ideal.span ((fun Q => blockProd f m Qᶜ) '' (blocks.parts : Set (Finset κ))))
    {C : RowRing S} (hC : (blockProd f m Finset.univ : RowRing S) * C = N) :
    ∃ (g : Finset κ → MvPolynomial S K) (E : Finset κ → RowRing S),
      C = ∑ Q ∈ blocks.parts, E Q ∧ ∀ Q ∈ blocks.parts, (blockProd f m Q : RowRing S) * E Q = g Q := by
  obtain ⟨g, hg⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' (R := MvPolynomial S K)).mp test
  choose G hG using fun Q => exists_block_inverse unit m Q
  refine ⟨g, fun Q => g Q * G Q, ?_, fun Q _ => ?_⟩
  · have total := hG Finset.univ
    have key : C = (N : RowRing S) * G Finset.univ := by
      rw [← hC, mul_right_comm, total, one_mul]
    rw [key, ← hg]
    have cast : ((∑ Q ∈ blocks.parts, g Q • blockProd f m Qᶜ : MvPolynomial S K) : RowRing S) =
        ∑ Q ∈ blocks.parts, (g Q : RowRing S) * (blockProd f m Qᶜ : RowRing S) := by
      change coeToMvPowerSeries.ringHom _ = _
      rw [map_sum]
      simp only [smul_eq_mul, map_mul, coeToMvPowerSeries.ringHom_apply]
    rw [cast, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q _ => ?_
    have split : (blockProd f m Finset.univ : RowRing S) =
        (blockProd f m Q : RowRing S) * (blockProd f m Qᶜ : RowRing S) := by
      rw [← coe_mul, blockProd, blockProd, blockProd, Finset.prod_mul_prod_compl]
    have inv : (blockProd f m Qᶜ : RowRing S) * G Finset.univ = G Q := by
      calc (blockProd f m Qᶜ : RowRing S) * G Finset.univ
          = ((blockProd f m Q : RowRing S) * G Q) *
              ((blockProd f m Qᶜ : RowRing S) * G Finset.univ) := by rw [hG Q, one_mul]
        _ = G Q * (((blockProd f m Q : RowRing S) * (blockProd f m Qᶜ : RowRing S)) *
              G Finset.univ) := by ring
        _ = G Q := by rw [← split, total, mul_one]
    rw [mul_assoc, inv]
  · rw [mul_left_comm, hG Q, mul_one]

/-- **Remark 6.4 (`covercost`), limiting directions.** Let the entries `B_ij` be written over
`D = ∏_ℓ f_ℓ^{m_ℓ}`, `f_ℓ(0) = 1`, with numerators `N_ij`, and let `blocks` be a partition of the factors
with `N_ij ∈ (D/D_Q : Q ∈ blocks)` for all `i, j`. Then all limiting directions of the support lie in the
regions `x ≥ b(Q)`, `Q ∈ blocks`.
Difference: `D` need not be the least common denominator, and the factors need not be irreducible or
distinct. -/
theorem partition_cover [Finite I] (hS : PrimeSet S) (B : I → L → RowRing S)
    (f : κ → MvPolynomial S K) (unit : ∀ ℓ, constantCoeff (f ℓ) = 1) (m : κ → ℕ)
    (N : I → L → MvPolynomial S K)
    (entries : ∀ i j, ((∏ ℓ, f ℓ ^ m ℓ : MvPolynomial S K) : RowRing S) * B i j = N i j)
    (blocks : Finpartition (Finset.univ : Finset κ))
    (test : ∀ i j, N i j ∈ Ideal.span
      ((fun Q => ∏ ℓ ∈ Qᶜ, f ℓ ^ m ℓ) '' (blocks.parts : Set (Finset κ)))) :
    ∀ x ∈ limitingSupport B, ∃ Q ∈ blocks.parts, ∀ p, blockShare f Q p ≤ x p := by
  choose g E sum quot using fun i j => entry_split unit m blocks (test i j) (entries i j)
  choose G hG using fun Q => exists_block_inverse unit m Q
  have supp : ∀ Q, SupportedIn (blockMonoid f Q) (G Q) := fun Q =>
    support_inverse (by rw [coeff_zero_coe, constant_blockProd unit]; exact one_ne_zero) (hG Q)
      (blockProd_supported f m Q)
  let ι := (i : I) × (j : L) × (Q : blocks.parts) × (g i j Q.val).support
  let T : ι → Set ℕ := fun t => {s | ∃ c ∈ blockMonoid f t.2.2.1.val, s = index S (t.2.2.2.val + c)}
  have sub : listSupport B ⊆ ⋃ t, T t := by
    rintro s ⟨i, j, a, nz, rfl⟩
    rw [sum i j, map_sum] at nz
    obtain ⟨Q, hQ, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have eq : E i j Q = (g i j Q : RowRing S) * G Q := by
      rw [← quot i j Q hQ, mul_right_comm, hG Q, one_mul]
    rw [eq, MvPowerSeries.coeff_mul] at nz
    obtain ⟨⟨u, c⟩, mem, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have hu : u ∈ (g i j Q).support := by
      have := left_ne_zero_of_mul nz
      rw [coeff_coe] at this
      exact mem_support_iff.mpr this
    refine Set.mem_iUnion.mpr ⟨⟨i, j, ⟨Q, hQ⟩, ⟨u, hu⟩⟩, c, supp Q c (right_ne_zero_of_mul nz), ?_⟩
    exact congrArg (index S) (Finset.HasAntidiagonal.mem_antidiagonal.mp mem).symm
  intro x hx
  rw [limitingSupport_eq] at hx
  obtain ⟨⟨i, j, Q, u⟩, ht⟩ := Set.mem_iUnion.mp
    (limSupport_iUnion T (Scope.limSupport_mono sub hx))
  refine ⟨Q.val, Q.property, fun p => ?_⟩
  refine Scope.limSupport_share p.property (Γ := blockShare f Q.val p * Lg u.val) ?_ ht
  rintro s ⟨c, hc, rfl⟩
  have low := blockMonoid_share hS f Q.val p hc
  have e : Lg (u.val + c) = Lg u.val + Lg c := by
    simp only [Lg, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  have fac : ((index S (u.val + c)).factorization (p : ℕ) : ℝ) = (u.val p : ℝ) + c p := by
    rw [indexFactor hS, Finsupp.add_apply]
    push_cast
    rfl
  have nn : (0 : ℝ) ≤ u.val p * Real.log ((p : ℕ) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg' p)
  rw [log_index hS, e]
  change _ ≤ ((index S (u.val + c)).factorization (p : ℕ) : ℝ) * Real.log ((p : ℕ) : ℝ)
  rw [fac, add_mul]
  linarith

/-- **Remark 6.4 (`covercost`), conclusion**: "Theorem 6.3 applies when `∑_{Q ∈ blocks} w(Q) < 1`", with
`w(Q) = 1 - ∑_p b_p(Q)`. The data are those of `partition_cover`; the conclusion is that of
Theorem 6.3 for values and ideal.
Uses: input (a), as Theorem 6.3. -/
theorem partition_values [ExternalInput.Evertse] [Fintype I] (hS : PrimeSet S) (B : I → L → RowRing S)
    (conductors : ∀ h : Label, some h ∈ L → h.level.primeFactors ⊆ S)
    (f : κ → MvPolynomial S K) (unit : ∀ ℓ, constantCoeff (f ℓ) = 1) (m : κ → ℕ)
    (N : I → L → MvPolynomial S K)
    (entries : ∀ i j, ((∏ ℓ, f ℓ ^ m ℓ : MvPolynomial S K) : RowRing S) * B i j = N i j)
    (blocks : Finpartition (Finset.univ : Finset κ))
    (test : ∀ i j, N i j ∈ Ideal.span
      ((fun Q => ∏ ℓ ∈ Qᶜ, f ℓ ^ m ℓ) '' (blocks.parts : Set (Finset κ))))
    (cost : ∑ Q ∈ blocks.parts, (1 - ∑ p, blockShare f Q p) < 1)
    (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    ∃ y : I → ℂ, (∀ i, Absolute embed (embed α) (action hS (B i)) (y i)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
        (Operators.classRank B : Cardinal) ∧
      RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] ℂ).toRingHom = Ideal.span (idealForms B α) := by
  have reg : ∀ i j, RegularOperator S (B i j) := fun i j =>
    ⟨N i j, ∏ ℓ, f ℓ ^ m ℓ, constant_blockProd unit m Finset.univ, entries i j⟩
  refine strictCover hS B reg conductors (ι := blocks.parts) (fun Q => blockShare f Q.val)
    (fun Q => blockShare_nonneg f Q.val) (fun Q => blockShare_sum hS f Q.val) ?_ ?_ α nz lt
  · rwa [Finset.sum_coe_sort blocks.parts fun Q => 1 - ∑ p, blockShare f Q p]
  · intro x hx
    obtain ⟨Q, hQ, h⟩ := partition_cover hS B f unit m N entries blocks test x hx
    exact ⟨⟨Q, hQ⟩, h⟩

end Partition

/-! ### Vertices of the Newton polytopes -/

/-- The exponent vector as a real vector. -/
def realVec (a : S →₀ ℕ) : S → ℝ := fun p => (a p : ℝ)

/-- The Newton polytope of a polynomial. -/
def newton (P : MvPolynomial S K) : Set (S → ℝ) := convexHull ℝ (realVec '' (P.support : Set (S →₀ ℕ)))

/-- "It suffices to take the nonzero vertices of each Newton polytope, since normalizing a convex
combination gives an average of the normalized vertices": the least share over the nonzero vertices
is `b_p(Q)`. -/
theorem blockShare_vertices (hS : PrimeSet S) (f : κ → MvPolynomial S K) (Q : Finset κ) (p : S) :
    sInf {x | ∃ ℓ ∈ Q, ∃ a ∈ (f ℓ).support, a ≠ 0 ∧
      realVec a ∈ (newton (f ℓ)).extremePoints ℝ ∧ x = share a p} = blockShare f Q p := by
  let R : Set ℝ := {x | ∃ ℓ ∈ Q, ∃ a ∈ (f ℓ).support, a ≠ 0 ∧
    realVec a ∈ (newton (f ℓ)).extremePoints ℝ ∧ x = share a p}
  have sub : R ⊆ shares f Q p := by
    rintro _ ⟨ℓ, hℓ, a, ha, nz, -, rfl⟩
    exact ⟨ℓ, hℓ, a, ha, nz, rfl⟩
  have low : ∀ x ∈ shares f Q p, ∃ y ∈ R, y ≤ x := by
    rintro _ ⟨ℓ, hℓ, a, ha, nz, rfl⟩
    by_contra none
    push Not at none
    -- the linear form `v_p log p - share a p * ∑ v_q log q` is positive at every nonzero vertex
    let form : (S → ℝ) →ₗ[ℝ] ℝ :=
      Real.log ((p : ℕ) : ℝ) • LinearMap.proj p -
        share a p • ∑ q : S, Real.log ((q : ℕ) : ℝ) • LinearMap.proj q
    have value (v : S → ℝ) : form v = Real.log ((p : ℕ) : ℝ) * v p -
        share a p * ∑ q : S, Real.log ((q : ℕ) : ℝ) * v q := by
      simp [form, LinearMap.sum_apply]
    have valueVec (b : S →₀ ℕ) : form (realVec b) =
        (b p : ℝ) * Real.log ((p : ℕ) : ℝ) - share a p * Lg b := by
      rw [value]
      simp only [realVec, Lg, mul_comm]
    have fin : (realVec '' ((f ℓ).support : Set (S →₀ ℕ))).Finite :=
      (f ℓ).support.finite_toSet.image _
    have compact : IsCompact (newton (f ℓ)) := fin.isCompact_convexHull ℝ
    let ψ : (S → ℝ) →ₗ[ℝ] ℝ := ∑ q : S, Real.log ((q : ℕ) : ℝ) • LinearMap.proj q
    have ψvec (b : S →₀ ℕ) : ψ (realVec b) = Lg b := by
      simp [ψ, LinearMap.sum_apply, realVec, Lg, mul_comm]
    -- every point of the polytope satisfies `form ≥ 0`, with equality only at points with `ψ = 0`
    let good : Set (S → ℝ) := {v | 0 ≤ form v ∧ 0 ≤ ψ v ∧ (form v = 0 → ψ v = 0)}
    have convex : Convex ℝ good := by
      rintro v ⟨v1, v2, v3⟩ w ⟨w1, w2, w3⟩ s t hs ht st
      have fv : form (s • v + t • w) = s * form v + t * form w := by simp [map_add]
      have pv : ψ (s • v + t • w) = s * ψ v + t * ψ w := by simp [map_add]
      refine ⟨?_, ?_, fun z => ?_⟩
      · rw [fv]
        positivity
      · rw [pv]
        positivity
      · rw [fv] at z
        have a1 : 0 ≤ s * form v := mul_nonneg hs v1
        have a2 : 0 ≤ t * form w := mul_nonneg ht w1
        have z1 : s * form v = 0 := by linarith
        have z2 : t * form w = 0 := by linarith
        rw [pv]
        have h1 : s * ψ v = 0 := by
          rcases mul_eq_zero.mp z1 with h | h
          · rw [h, zero_mul]
          · rw [v3 h, mul_zero]
        have h2 : t * ψ w = 0 := by
          rcases mul_eq_zero.mp z2 with h | h
          · rw [h, zero_mul]
          · rw [w3 h, mul_zero]
        rw [h1, h2, add_zero]
    have verts : (newton (f ℓ)).extremePoints ℝ ⊆ good := by
      intro v hv
      obtain ⟨b, hb, rfl⟩ := extremePoints_convexHull_subset hv
      by_cases z : b = 0
      · subst z
        refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [valueVec, ψvec, Lg]
      · have gt := none _ ⟨ℓ, hℓ, b, hb, z, hv, rfl⟩
        have lb := Lg_pos hS z
        rw [share_eq b, lt_div_iff₀ lb] at gt
        have pos : 0 < form (realVec b) := by
          rw [valueVec]
          linarith
        exact ⟨pos.le, by rw [ψvec]; exact lb.le, fun h => absurd h pos.ne'⟩
    have hull : newton (f ℓ) ⊆ good := by
      have finv : ((newton (f ℓ)).extremePoints ℝ).Finite := fin.subset extremePoints_convexHull_subset
      have km := closure_convexHull_extremePoints compact (convex_convexHull ℝ _)
      rw [(finv.isClosed_convexHull ℝ).closure_eq] at km
      rw [← km]
      exact convexHull_min verts convex
    have ha' : realVec a ∈ good := hull (subset_convexHull ℝ _ ⟨a, ha, rfl⟩)
    have la := Lg_pos hS nz
    have zero : form (realVec a) = 0 := by
      rw [valueVec, share_eq]
      field_simp
      ring
    have := ha'.2.2 zero
    rw [ψvec] at this
    exact la.ne' this
  change sInf R = sInf (shares f Q p)
  by_cases e : (shares f Q p).Nonempty
  · obtain ⟨x, hx⟩ := e
    obtain ⟨y, hy, -⟩ := low x hx
    refine le_antisymm (le_csInf ⟨x, hx⟩ fun z hz => ?_)
      (csInf_le_csInf (shares_finite f Q p).bddBelow ⟨y, hy⟩ sub)
    obtain ⟨w, hw, le⟩ := low z hz
    exact (csInf_le ((shares_finite f Q p).subset sub).bddBelow hw).trans le
  · rw [Set.not_nonempty_iff_eq_empty] at e
    rw [e, Set.subset_empty_iff.mp (sub.trans e.subset)]

end CandidateI.Printed
