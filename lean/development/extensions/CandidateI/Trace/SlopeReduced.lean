import CandidateI.Trace.Slopes
import CandidateI.Trace.MinimumWeight

/-!
# Slopes read on the reduced denominators

Article I, `orders.tex`, Section 5.3. In print the slope of a class of the fixed space is the
largest `L(b)/b_p` over the nonconstant monomials of its reduced denominators, normalized by
`D(0) = 1`; the slope of a product is the larger of the two slopes "by multiplication of the
leading forms for `L(b) - σ b_p`", and a factor of a product of smaller slope has smaller slope.
`Slopes.SlopeAtMost` and `Slopes.SlopeBelow` ask for some common denominator, reduced or not.

* `factor_nonpos`, `factor_neg`: the statement on the factors of a product.
* `slopeAtMost_iff`, `slopeBelow_iff`: for reduced fractions `B_l = N_l/Q_l`, `Q_l(0) = 1`, the two
  notions are the printed conditions on the monomials of the `Q_l`; the restriction of each `Q_l` to
  `X_p = 0` is then `1`, as in (F2).
Uses: none.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript MvPolynomial Real I4Contacto
open scoped Classical

namespace CandidateI.Trace.SlopeReduced

noncomputable section

open CandidateI.Trace.Slopes CandidateI.Trace.MinimumWeight

variable {S : Alphabet} {L : Labels}

/-! ### Factors of a product -/

theorem finiteBelow_poly (φ : (S →₀ ℕ) →+ ℝ) (G : MvPolynomial S K) :
    FiniteBelow φ (G : RowRing S) := fun _ =>
  G.support.finite_toSet.subset fun a ha => by
    have h := ha.1
    rw [MvPolynomial.coeff_coe] at h
    exact mem_support_iff.mpr h

/-- An exponent of `Q` of largest weight `φ`, and `G(0) ≠ 0`: the product has an exponent `r` with
`φ(e) ≤ φ(r)` and `e_j ≤ r_j`. -/
theorem lift_exponent (φ : (S →₀ ℕ) →+ ℝ) {Q G : MvPolynomial S K} (hG : G.coeff 0 ≠ 0)
    {e : S →₀ ℕ} (he : Q.coeff e ≠ 0) (max : ∀ q, Q.coeff q ≠ 0 → φ q ≤ φ e) (j : S) :
    ∃ r, (Q * G).coeff r ≠ 0 ∧ e j ≤ r j ∧ φ e ≤ φ r := by
  have G0 : (G : RowRing S) ≠ 0 := by
    intro h
    apply hG
    rw [← MvPolynomial.coeff_coe, h, map_zero]
  obtain ⟨r, h1, h2, h3⟩ := lowest_product (-φ) G0 (finiteBelow_poly (-φ) G) he
    (fun q hq => by
      rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply]
      exact neg_le_neg (max q hq)) j
  refine ⟨r, ?_, h2, ?_⟩
  · rwa [← MvPolynomial.coe_mul, MvPolynomial.coeff_coe] at h1
  · have h := h3 0 (by rwa [MvPolynomial.coeff_coe])
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, map_zero, add_zero] at h
    exact neg_le_neg_iff.mp h

/-- If the weight is `≤ 0` on the exponents of `Q G`, `Q(0) ≠ 0 ≠ G(0)`, it is `≤ 0` on those of
`Q`. -/
theorem factor_nonpos (φ : (S →₀ ℕ) →+ ℝ) {Q G : MvPolynomial S K} (hG : G.coeff 0 ≠ 0)
    (h : ∀ b, (Q * G).coeff b ≠ 0 → φ b ≤ 0) : ∀ b, Q.coeff b ≠ 0 → φ b ≤ 0 := by
  intro b hb
  by_cases b0 : b = 0
  · rw [b0, map_zero]
  obtain ⟨j, -⟩ := Finsupp.ne_iff.mp b0
  obtain ⟨e, he, max⟩ := Finset.exists_max_image Q.support φ ⟨b, mem_support_iff.mpr hb⟩
  obtain ⟨r, h1, -, h3⟩ := lift_exponent φ hG (mem_support_iff.mp he)
    (fun q hq => max q (mem_support_iff.mpr hq)) j
  exact (max b (mem_support_iff.mpr hb)).trans (h3.trans (h r h1))

/-- If the weight is negative on the nonzero exponents of `Q G`, `G(0) ≠ 0`, it is negative on
those of `Q`. -/
theorem factor_neg (φ : (S →₀ ℕ) →+ ℝ) {Q G : MvPolynomial S K} (hG : G.coeff 0 ≠ 0)
    (h : ∀ b, (Q * G).coeff b ≠ 0 → b ≠ 0 → φ b < 0) :
    ∀ b, Q.coeff b ≠ 0 → b ≠ 0 → φ b < 0 := by
  intro b hb b0
  have weak : ∀ q, Q.coeff q ≠ 0 → φ q ≤ 0 := factor_nonpos φ hG fun q hq => by
    by_cases q0 : q = 0
    · rw [q0, map_zero]
    · exact (h q hq q0).le
  by_contra nonneg
  have zero : φ b = 0 := le_antisymm (weak b hb) (not_lt.mp nonneg)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp b0
  obtain ⟨r, h1, h2, h3⟩ := lift_exponent φ hG hb (fun q hq => by
    rw [zero]
    exact weak q hq) j
  have r0 : r ≠ 0 := by
    rintro rfl
    exact hj (Nat.le_zero.mp h2)
  rw [zero] at h3
  exact absurd (h r h1 r0) (not_lt.mpr h3)

/-! ### Reduced denominators -/

/-- `B_l = N_l/Q_l` in lowest terms, with `Q_l(0) = 1`. -/
def Reduced (B : L → RowRing S) (N Q : L → MvPolynomial S K) : Prop :=
  ∀ l, IsRelPrime (N l) (Q l) ∧ (Q l).coeff 0 = 1 ∧ (Q l : RowRing S) * B l = N l

/-- A reduced denominator divides every denominator. -/
theorem denominator_dvd {B : RowRing S} {N Q D M : MvPolynomial S K} (rel : IsRelPrime N Q)
    (red : (Q : RowRing S) * B = N) (clear : (D : RowRing S) * B = M) : Q ∣ D := by
  refine rel.symm.dvd_of_dvd_mul_right ⟨M, ?_⟩
  refine MvPolynomial.coe_injective _ _ ?_
  change ((D * N : MvPolynomial S K) : RowRing S) = ((Q * M : MvPolynomial S K) : RowRing S)
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← red, ← clear]
  ring

/-- If `Q(0) = 1` and `L(b) ≤ σ b_p` on the exponents `b ≠ 0` of `Q`, then `Q = 1` at `X_p = 0`. -/
theorem restricts_to_one (hs : PrimeSet S) (x : S) {σ : ℝ} {Q : MvPolynomial S K}
    (one : Q.coeff 0 = 1) (cone : ∀ b ∈ Q.support, b ≠ 0 → logSum x b ≤ σ * b x) :
    X x ∣ 1 - Q := by
  have pos : ∀ b ∈ Q.support, b ≠ 0 → b x ≠ 0 := by
    intro b hb b0 bx
    have h := cone b hb b0
    rw [bx, Nat.cast_zero, mul_zero] at h
    have zero : ∑ j ∈ Finset.univ.erase x, (b j : ℝ) * log (j.val : ℝ) = 0 :=
      le_antisymm h (logSum_nonneg hs x b)
    have terms : ∀ j ∈ Finset.univ.erase x, (b j : ℝ) * log (j.val : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _)
        (log_nonneg (by exact_mod_cast (hs _ j.property).one_le)))).mp zero
    refine b0 (Finsupp.ext fun j => ?_)
    by_cases hj : j = x
    · rw [hj, bx]
      rfl
    · have hl : log (j.val : ℝ) ≠ 0 :=
        (log_pos (by exact_mod_cast (hs _ j.property).one_lt)).ne'
      have h1 := (mul_eq_zero.mp (terms j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))).resolve_right hl
      exact Nat.cast_eq_zero.mp h1
  have mem : (0 : S →₀ ℕ) ∈ Q.support := mem_support_iff.mpr (by rw [one]; exact one_ne_zero)
  have h := Q.support_sum_monomial_coeff
  rw [← Finset.add_sum_erase _ _ mem, one, monomial_zero', C_1] at h
  obtain ⟨g, hg⟩ : X x ∣ ∑ b ∈ Q.support.erase 0, monomial b (Q.coeff b) := by
    refine Finset.dvd_sum fun b hb => X_dvd_monomial.mpr (Or.inr ?_)
    obtain ⟨b0, hb⟩ := Finset.mem_erase.mp hb
    exact pos b hb b0
  exact ⟨-g, by linear_combination h - hg⟩

/-- The other factor of a denominator with constant term `1`. -/
theorem cofactor {x : S} {D Q G : MvPolynomial S K} (sec : X x ∣ 1 - D) (eq : D = Q * G) :
    G.coeff 0 ≠ 0 := by
  intro h
  have h' : constantCoeff G = 0 := by
    rw [constantCoeff_eq]
    exact h
  have one : constantCoeff D = 1 := (sectionPositive x sec).1
  rw [eq, map_mul, h', mul_zero] at one
  exact zero_ne_one one

/-- **`SlopeAtMost` on the reduced denominators.** For `B_l = N_l/Q_l` in lowest terms,
`Q_l(0) = 1`: the slope is at most `σ` exactly when every `Q_l` restricts to `1` at `X_p = 0` and
every nonconstant monomial `b` of every `Q_l` has `L(b) ≤ σ b_p`. -/
theorem slopeAtMost_iff (hs : PrimeSet S) (x : S) (σ : ℝ) {B : L → RowRing S}
    {N Q : L → MvPolynomial S K} (red : Reduced B N Q) :
    SlopeAtMost x σ B ↔
      ∀ l, X x ∣ 1 - Q l ∧ ∀ b ∈ (Q l).support, b ≠ 0 → logSum x b ≤ σ * b x := by
  constructor
  · rintro ⟨D, clear, sec, cone⟩ l
    obtain ⟨rel, one, eq⟩ := red l
    obtain ⟨M, hM⟩ := clear l
    obtain ⟨G, hG⟩ := denominator_dvd rel eq hM
    have key : ∀ b ∈ (Q l).support, b ≠ 0 → logSum x b ≤ σ * b x := fun b hb _ => by
      have h := factor_nonpos (logWeight hs x (log (x.val : ℝ) + σ)) (cofactor sec hG)
        (fun r hr => by
          rw [← hG] at hr
          by_cases r0 : r = 0
          · rw [r0, map_zero]
          · rw [logWeight_eq]
            exact sub_nonpos.mpr (cone r (mem_support_iff.mpr hr) r0)) b (mem_support_iff.mp hb)
      rw [logWeight_eq] at h
      exact sub_nonpos.mp h
    exact ⟨restricts_to_one hs x one key, key⟩
  · intro h
    obtain ⟨D, M, sec, clear, cone⟩ := common_atMost hs x σ (fun l (_ : L) => B l)
      fun l => ⟨Q l, fun _ => ⟨N l, (red l).2.2⟩, (h l).1, (h l).2⟩
    refine ⟨D, fun l => ⟨M l l, clear l l⟩, sec, fun b hb _ => ?_⟩
    have := cone b hb
    rw [logWeight_eq] at this
    exact sub_nonpos.mp this

/-- **`SlopeBelow` on the reduced denominators.** The same with `L(b) < σ b_p`. -/
theorem slopeBelow_iff (hs : PrimeSet S) (x : S) (σ : ℝ) {B : L → RowRing S}
    {N Q : L → MvPolynomial S K} (red : Reduced B N Q) :
    SlopeBelow x σ B ↔
      ∀ l, X x ∣ 1 - Q l ∧ ∀ b ∈ (Q l).support, b ≠ 0 → logSum x b < σ * b x := by
  constructor
  · rintro ⟨D, clear, sec, cone⟩ l
    obtain ⟨rel, one, eq⟩ := red l
    obtain ⟨M, hM⟩ := clear l
    obtain ⟨G, hG⟩ := denominator_dvd rel eq hM
    have key : ∀ b ∈ (Q l).support, b ≠ 0 → logSum x b < σ * b x := fun b hb b0 => by
      have h := factor_neg (logWeight hs x (log (x.val : ℝ) + σ)) (cofactor sec hG)
        (fun r hr r0 => by
          rw [← hG] at hr
          rw [logWeight_eq]
          exact sub_neg.mpr (cone r (mem_support_iff.mpr hr) r0)) b (mem_support_iff.mp hb) b0
      rw [logWeight_eq] at h
      exact sub_neg.mp h
    exact ⟨restricts_to_one hs x one fun b hb b0 => (key b hb b0).le, key⟩
  · intro h
    obtain ⟨D, M, slow, clear⟩ := common_below hs x σ (fun l (_ : L) => B l)
      fun l => ⟨Q l, fun _ => ⟨N l, (red l).2.2⟩, (h l).1, (h l).2⟩
    obtain ⟨sec, cone⟩ := (slow_iff hs x σ D).mp slow
    exact ⟨D, fun l => ⟨M l l, clear l l⟩, sec, cone⟩

end

end CandidateI.Trace.SlopeReduced
