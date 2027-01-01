import CandidateI.Printed.FaceExamples
import CandidateI.Printed.Partition
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The example after Remark 6.4 (`covercost`)

Article I, Section 6.4 (`cover.tex`, lines 51 to 62). For distinct primes `p, q, r` with `r < min(p, q)`
let `X = X_p`, `Y = X_q`, `Z = X_r`, `U = 1 - X(1 + Z)` and `V = 1 - Y(1 + Z)`.

* `wing_width`: the widths `w({U})`, `w({V})` are below `1/2`;
* `wings_joint`: the list `1/U, 1/V` has a strict cover;
* `wings_product`: `1/(UV)` has no strict cover;
* `wings_multiplicity`: for denominator `U²V²` the numerator `U + V` vanishes on the common zeros of `U`
  and `V` but is not in `(U², V²)`, its `X`-derivative at `(1, 1, 0)` being `-1`; `U² + V²` is in it.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Contacto MvPolynomial
open CandidateI.Thin CandidateI.Thin.TraceTest
open CandidateI.Thin.Final (listSupport limitingSupport)
open scoped Classical

noncomputable section
namespace CandidateI.Printed

variable {S : Alphabet}

/-- The polynomial `1 - X_w (1 + X_r)`. -/
def wing (w r : S) : MvPolynomial S K := 1 - X w * (1 + X r)

/-- The exponents of `X_w` and `X_w X_r`. -/
def wingSteps (w r : S) : Fin 2 → S →₀ ℕ :=
  ![Finsupp.single w 1, Finsupp.single w 1 + Finsupp.single r 1]

theorem wing_eq (w r : S) : wing w r = 1 - ∑ i, monomial (wingSteps w r i) (1 : K) := by
  have h : (X w * X r : MvPolynomial S K) =
      monomial (Finsupp.single w 1 + Finsupp.single r 1) 1 := by
    rw [X, X, monomial_mul_monomial, one_mul]
  rw [wing, mul_add, mul_one, h, Fin.sum_univ_two]
  rfl

theorem wingSteps_ne (w r : S) (i : Fin 2) : wingSteps w r i ≠ 0 := by
  intro z
  have h := DFunLike.congr_fun z w
  fin_cases i
  · change (Finsupp.single w 1 : S →₀ ℕ) w = 0 at h
    rw [Finsupp.single_eq_same] at h
    exact one_ne_zero h
  · change (Finsupp.single w 1 + Finsupp.single r 1 : S →₀ ℕ) w = 0 at h
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
    omega

theorem constant_wing (w r : S) : constantCoeff (wing w r) = 1 := by
  simp [wing]

theorem wing_support {w r : S} {a : S →₀ ℕ} (h : a ∈ (wing w r).support) (nz : a ≠ 0) :
    ∃ i, a = wingSteps w r i := by
  by_contra! none
  rw [mem_support_iff, wing_eq, coeff_sub, coeff_one, ite_eq_right nz.symm, coeff_sum] at h
  simp only [coeff_monomial] at h
  rw [Finset.sum_eq_zero fun i _ => ite_eq_right (none i).symm, sub_zero] at h
  exact h rfl

theorem step_mem_support {w r : S} : Finsupp.single w 1 ∈ (wing w r).support := by
  have ne : ¬ (Finsupp.single w 1 + Finsupp.single r 1 : S →₀ ℕ) = Finsupp.single w 1 := by
    intro e
    have := congrArg Finsupp.degree e
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at this
    omega
  have z : ¬ (0 : S →₀ ℕ) = Finsupp.single w 1 := (wingSteps_ne w r 0).symm
  rw [mem_support_iff, wing_eq, coeff_sub, coeff_one, ite_eq_right z, coeff_sum, Fin.sum_univ_two]
  change (0 : K) - ((monomial (Finsupp.single w 1) (1 : K)).coeff (Finsupp.single w 1) +
    (monomial (Finsupp.single w 1 + Finsupp.single r 1) (1 : K)).coeff (Finsupp.single w 1)) ≠ 0
  rw [coeff_monomial, coeff_monomial, ite_eq_left rfl, ite_eq_right ne, add_zero, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

theorem Lg_single (w : S) : Lg (Finsupp.single w 1) = Real.log ((w : ℕ) : ℝ) := by
  unfold Lg
  rw [Finset.sum_eq_single w]
  · rw [Finsupp.single_eq_same, Nat.cast_one, one_mul]
  · intro b _ h
    rw [Finsupp.single_eq_of_ne h, Nat.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ w) h

/-- **After Remark 6.4**: "The two widths `w({U})` and `w({V})` are below `1/2`." -/
theorem wing_width (hS : PrimeSet S) {κ : Type} (f : κ → MvPolynomial S K) (ℓ : κ) {w r : S}
    (hf : f ℓ = wing w r) (lt : (r : ℕ) < w) : 1 - ∑ p, blockShare f {ℓ} p < 1 / 2 := by
  have lr : 0 < Real.log ((r : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (hS r r.2).one_lt)
  have lw : Real.log ((r : ℕ) : ℝ) < Real.log ((w : ℕ) : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (hS r r.2).pos) (by exact_mod_cast lt)
  have wr : r ≠ w := fun e => lt.ne (congrArg Subtype.val e)
  have big : 1 / 2 < blockShare f {ℓ} w := by
    obtain ⟨ℓ', hℓ', a, ha, nz, e⟩ := (blockShare_isLeast f {ℓ} w
      ⟨ℓ, Finset.mem_singleton_self ℓ, _, by rw [hf]; exact step_mem_support, by simp⟩).1
    rw [Finset.mem_singleton.mp hℓ', hf] at ha
    rw [e, share_eq]
    obtain ⟨i, rfl⟩ := wing_support ha nz
    fin_cases i
    · change 1 / 2 < ((Finsupp.single w 1 : S →₀ ℕ) w : ℝ) * _ / Lg (Finsupp.single w 1)
      rw [Lg_single, Finsupp.single_eq_same, Nat.cast_one, one_mul, div_self (lr.trans lw).ne']
      norm_num
    · change 1 / 2 < ((Finsupp.single w 1 + Finsupp.single r 1 : S →₀ ℕ) w : ℝ) * _ /
        Lg (Finsupp.single w 1 + Finsupp.single r 1)
      have sum : Lg (Finsupp.single w 1 + Finsupp.single r 1 : S →₀ ℕ) =
          Real.log ((w : ℕ) : ℝ) + Real.log ((r : ℕ) : ℝ) := by
        rw [← Lg_single w, ← Lg_single r]
        simp only [Lg, Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      rw [sum, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne wr.symm, add_zero,
        Nat.cast_one, one_mul, lt_div_iff₀ (by linarith)]
      linarith
  have := Finset.single_le_sum (f := fun p => blockShare f {ℓ} p)
    (fun p _ => blockShare_nonneg f {ℓ} p) (Finset.mem_univ w)
  linarith

/-- **After Remark 6.4**: "so `1/U, 1/V` pass jointly". The regions are those of the partition into the
two blocks `{U}`, `{V}` of the denominator `UV`. -/
theorem wings_joint (hS : PrimeSet S) {p q r : S} (hp : (r : ℕ) < p) (hq : (r : ℕ) < q)
    (Θ : Option Label) (B : Fin 2 → ({Θ} : Labels) → RowRing S)
    (hU : ∀ j, (wing p r : RowRing S) * B 0 j = 1) (hV : ∀ j, (wing q r : RowRing S) * B 1 j = 1) :
    ∃ b : Fin 2 → S → ℝ, (∀ i ℓ, 0 ≤ b i ℓ) ∧ (∀ i, ∑ ℓ, b i ℓ ≤ 1) ∧
      ∑ i, (1 - ∑ ℓ, b i ℓ) < 1 ∧ ∀ x ∈ limitingSupport B, ∃ i, ∀ ℓ, b i ℓ ≤ x ℓ := by
  let f : Fin 2 → MvPolynomial S K := ![wing p r, wing q r]
  let blocks : Finpartition (Finset.univ : Finset (Fin 2)) := ⊥
  have parts (Q : Finset (Fin 2)) : Q ∈ blocks.parts ↔ ∃ ℓ, Q = {ℓ} := by
    rw [Finpartition.mem_bot_iff]
    simp only [Finset.mem_univ, true_and, eq_comm]
  have cover := partition_cover hS B f
    (fun ℓ => by fin_cases ℓ; exacts [constant_wing p r, constant_wing q r]) (fun _ => 1)
    (fun i _ => if i = 0 then wing q r else wing p r) (fun i j => by
      rw [Fin.prod_univ_two, pow_one, pow_one]
      change ((wing p r * wing q r : MvPolynomial S K) : RowRing S) * B i j = _
      rw [coe_mul]
      fin_cases i
      · change (wing p r : RowRing S) * wing q r * B 0 j = wing q r
        rw [mul_right_comm, hU, one_mul]
      · change (wing p r : RowRing S) * wing q r * B 1 j = wing p r
        rw [mul_assoc, hV, mul_one]) blocks (fun i _ => by
      refine Ideal.subset_span ⟨{i}, (parts _).mpr ⟨i, rfl⟩, ?_⟩
      fin_cases i
      · change ∏ ℓ ∈ ({0} : Finset (Fin 2))ᶜ, f ℓ ^ 1 = wing q r
        rw [show ({0} : Finset (Fin 2))ᶜ = {1} by decide, Finset.prod_singleton, pow_one]
        rfl
      · change ∏ ℓ ∈ ({1} : Finset (Fin 2))ᶜ, f ℓ ^ 1 = wing p r
        rw [show ({1} : Finset (Fin 2))ᶜ = {0} by decide, Finset.prod_singleton, pow_one]
        rfl)
  refine ⟨fun ℓ => blockShare f {ℓ}, fun ℓ => blockShare_nonneg f {ℓ},
    fun ℓ => blockShare_sum hS f {ℓ}, ?_, fun x hx => ?_⟩
  · rw [Fin.sum_univ_two]
    have h0 := wing_width hS f 0 (w := p) (r := r) rfl hp
    have h1 := wing_width hS f 1 (w := q) (r := r) rfl hq
    linarith
  · obtain ⟨Q, hQ, h⟩ := cover x hx
    obtain ⟨ℓ, rfl⟩ := (parts Q).mp hQ
    exact ⟨ℓ, h⟩

theorem index_add (a b : S →₀ ℕ) : index S (a + b) = index S a * index S b := by
  simp only [index, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

/-- **After Remark 6.4**: "The fraction `1/(UV)` has no strict cover at all, since setting `Z = 0` shows
that its support contains the whole face of `p` and `q`." The first conclusion is the statement on the
support. -/
theorem wings_product (hS : PrimeSet S) {p q : S} (r : S) (ne : p ≠ q) (Θ : Option Label)
    (B : RowRing S) (hB : ((wing p r * wing q r : MvPolynomial S K) : RowRing S) * B = 1) :
    (∀ m n : ℕ, (p : ℕ) ^ m * (q : ℕ) ^ n ∈ listSupport (oneSymbol Θ B)) ∧
      ∀ {ι : Type} [Fintype ι] (b : ι → S → ℝ), (∀ i ℓ, 0 ≤ b i ℓ) → (∀ i, ∑ ℓ, b i ℓ ≤ 1) →
        ∑ i, (1 - ∑ ℓ, b i ℓ) < 1 →
        ¬ ∀ x ∈ limitingSupport (oneSymbol Θ B), ∃ i, ∀ ℓ, b i ℓ ≤ x ℓ := by
  have full : ∀ m n : ℕ, (p : ℕ) ^ m * (q : ℕ) ^ n ∈ listSupport (oneSymbol Θ B) := by
    intro m n
    obtain ⟨G, hG⟩ := exists_inverse (wingSteps_ne p r)
    obtain ⟨H, hH⟩ := exists_inverse (wingSteps_ne q r)
    have eB : B = G * H := by
      rw [← wing_eq] at hG hH
      rw [coe_mul] at hB
      calc B = ((wing p r : RowRing S) * G) * ((wing q r : RowRing S) * H) * B := by
            rw [hG, hH, one_mul, one_mul]
        _ = G * H * ((wing p r : RowRing S) * wing q r * B) := by ring
        _ = G * H := by rw [hB, mul_one]
    choose g hg posG using coeff_inverse (wingSteps_ne p r) hG
    choose h hh posH using coeff_inverse (wingSteps_ne q r) hH
    have inG : Finsupp.single p m ∈ AddSubmonoid.closure (Set.range (wingSteps p r)) := by
      have : Finsupp.single p m = m • wingSteps p r 0 := by
        change _ = m • Finsupp.single p 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self 0)) m
    have inH : Finsupp.single q n ∈ AddSubmonoid.closure (Set.range (wingSteps q r)) := by
      have : Finsupp.single q n = n • wingSteps q r 0 := by
        change _ = n • Finsupp.single q 1
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self 0)) n
    refine mem_oneSymbol.mpr ⟨Finsupp.single p m + Finsupp.single q n, ?_, ?_⟩
    · rw [eB, MvPowerSeries.coeff_mul]
      have cast : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single p m + Finsupp.single q n),
          MvPowerSeries.coeff x.1 G * MvPowerSeries.coeff x.2 H =
          ((∑ x ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.single p m + Finsupp.single q n),
            g x.1 * h x.2 : ℕ) : K) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [hg, hh, Nat.cast_mul]
      rw [cast]
      refine Nat.cast_ne_zero.mpr fun z => ?_
      have := Finset.sum_eq_zero_iff.mp z (Finsupp.single p m, Finsupp.single q n)
        (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
      exact mul_ne_zero ((posG _).mpr inG) ((posH _).mpr inH) this
    · rw [index_add, index_single, index_single]
  exact ⟨full, fun b hb hb₁ strict => noface hS (oneSymbol Θ B) ne full b hb hb₁ strict⟩

/-- **After Remark 6.4**, multiplicity in the ideal test. The point is `(1, 1, 0)`. -/
theorem wings_multiplicity {p q r : S} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    (∀ x : S → K, eval x (wing p r) = 0 → eval x (wing q r) = 0 → eval x (wing p r + wing q r) = 0) ∧
      wing p r + wing q r ∉ Ideal.span {wing p r ^ 2, wing q r ^ 2} ∧
      eval (fun ℓ => if ℓ = p ∨ ℓ = q then 1 else 0) (pderiv p (wing p r + wing q r)) = -1 ∧
      wing p r ^ 2 + wing q r ^ 2 ∈ Ideal.span {wing p r ^ 2, wing q r ^ 2} := by
  let x : S → K := fun ℓ => if ℓ = p ∨ ℓ = q then 1 else 0
  have xp : x p = 1 := ite_eq_left (Or.inl rfl)
  have xq : x q = 1 := ite_eq_left (Or.inr rfl)
  have xr : x r = 0 := ite_eq_right (by rintro (h | h); exacts [pr h.symm, qr h.symm])
  have value (w : S) (hw : x w = 1) : eval x (wing w r) = 0 := by
    simp only [wing, map_sub, map_one, map_mul, map_add, eval_X, hw, xr]
    ring
  have dX (w : S) : pderiv p (X w : MvPolynomial S K) = if w = p then 1 else 0 := by
    rw [pderiv_X, Pi.single_apply]
  have slope : eval x (pderiv p (wing p r + wing q r)) = -1 := by
    simp only [wing, map_add, map_sub, Derivation.leibniz, Derivation.map_one_eq_zero, dX, smul_eq_mul,
      ite_eq_right pr.symm, ite_eq_right pq.symm, ite_true, map_mul, map_one, map_zero, eval_X, xp, xq, xr]
    ring
  refine ⟨fun y h1 h2 => by rw [map_add, h1, h2, add_zero], fun mem => ?_, slope,
    add_mem (Ideal.subset_span (Or.inl rfl)) (Ideal.subset_span (Or.inr rfl))⟩
  obtain ⟨a, b, e⟩ := Ideal.mem_span_pair.mp mem
  have zero : eval x (pderiv p (wing p r + wing q r)) = 0 := by
    rw [← e]
    simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, map_mul, map_pow, smul_eq_mul,
      nsmul_eq_mul, value p xp, value q xq]
    ring
  rw [slope] at zero
  exact neg_ne_zero.mpr one_ne_zero zero

end CandidateI.Printed
