import CandidateI.IncrementsAll
import ArticleOne.I4ContactoOrder
import ArticleOne.I4BaseOperators

/-!
# Slopes of a list in the fixed space, and Lemma 5.5 (`incrementtests`)

Article I, `orders.tex`, Section 5.3. For an operator index `b` with `p`-exponent `b_p` put
`L(b) = ∑_{j ≠ p} b_j log j`. A class in the space fixed by the `p`-power rotations has reduced
denominators which restrict to `1` at `X_p = 0` (F2), and its slope is the largest `L(b)/b_p` over
the nonconstant denominator monomials. The list `f_*` of Section 5.3 consists of classes of slope
at most `σ`, no nonzero combination of which has smaller slope.

* `SlopeAtMost x σ B`, `SlopeBelow x σ B`: some polynomial `D` with `X_p ∣ 1 - D` clears the
  symbol vector `B`, and every monomial `b ≠ 0` of `D` has `L(b) ≤ σ b_p`, respectively
  `L(b) < σ b_p`. Since the leading forms for `L(b) - σ b_p` multiply, these say that the slope of
  `B` is at most `σ`, respectively smaller than `σ`.
* `increments`: Lemma 5.5 for such a list with `σ > 0`, with `β = p exp σ`, every sufficiently
  large `n` and every `ξ ∈ K` of order `p^n`.
-/

set_option autoImplicit false

open ArticleI MvPolynomial Real I4Contacto
open I4Base.Operators (action action_zero action_clear)
open scoped Classical

namespace CandidateI.Trace.Slopes

noncomputable section

variable {S : Alphabet} {L : Labels}

/-! ### Slopes -/

/-- `L(b) = ∑_{j ≠ p} b_j log j`. -/
def logSum (x : S) (b : Expn S) : ℝ :=
  ∑ j ∈ Finset.univ.erase x, (b j : ℝ) * log (j.val : ℝ)

/-- The slope of the symbol vector `B` with respect to `X_p` is at most `σ`. -/
def SlopeAtMost (x : S) (σ : ℝ) (B : L → RowRing S) : Prop :=
  ∃ D : MvPolynomial S K, (∀ l, ∃ N : MvPolynomial S K, (D : RowRing S) * B l = N) ∧
    X x ∣ 1 - D ∧ ∀ b ∈ D.support, b ≠ 0 → logSum x b ≤ σ * b x

/-- The slope of the symbol vector `B` with respect to `X_p` is smaller than `σ`. -/
def SlopeBelow (x : S) (σ : ℝ) (B : L → RowRing S) : Prop :=
  ∃ D : MvPolynomial S K, (∀ l, ∃ N : MvPolynomial S K, (D : RowRing S) * B l = N) ∧
    X x ∣ 1 - D ∧ ∀ b ∈ D.support, b ≠ 0 → logSum x b < σ * b x

/-- The weight of the elimination argument for `r = log p + σ` is `L(b) - σ b_p`. -/
theorem logWeight_eq (hs : PrimeSet S) (x : S) (σ : ℝ) (b : Expn S) :
    logWeight hs x (log (x.val : ℝ) + σ) b = logSum x b - σ * b x := by
  have h : log (index S b : ℝ) = ∑ j : S, (b j : ℝ) * log (j.val : ℝ) := by
    unfold index
    rw [Nat.cast_prod, Real.log_prod (fun j _ => by
      exact_mod_cast (pow_pos (hs _ j.property).pos _).ne')]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  change log (index S b : ℝ) - (b x : ℝ) * (log (x.val : ℝ) + σ) = _
  rw [h, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  unfold logSum
  ring

theorem slow_iff (hs : PrimeSet S) (x : S) (σ : ℝ) (D : MvPolynomial S K) :
    Slow x (logWeight hs x (log (x.val : ℝ) + σ)) D ↔
      X x ∣ 1 - D ∧ ∀ b ∈ D.support, b ≠ 0 → logSum x b < σ * b x := by
  unfold Slow
  simp only [logWeight_eq, sub_neg]

theorem logSum_nonneg (hs : PrimeSet S) (x : S) (b : Expn S) : 0 ≤ logSum x b :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by exact_mod_cast (hs _ j.property).one_le))

/-! ### Common denominators -/

theorem dvd_one_sub_prod {I : Type} (x : S) (D : I → MvPolynomial S K)
    (h : ∀ i, X x ∣ 1 - D i) (t : Finset I) : X x ∣ 1 - ∏ i ∈ t, D i := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, show 1 - D i * (∏ j ∈ t, D j) =
      (1 - D i) + D i * (1 - ∏ j ∈ t, D j) by ring]
    exact dvd_add (h i) (dvd_mul_of_dvd_right ih _)

theorem clears_prod {I : Type} [Fintype I] (B : I → L → RowRing S) (D : I → MvPolynomial S K)
    (h : ∀ i l, ∃ N : MvPolynomial S K, (D i : RowRing S) * B i l = N) (i : I) (l : L) :
    ∃ N : MvPolynomial S K, ((∏ j, D j : MvPolynomial S K) : RowRing S) * B i l = N := by
  obtain ⟨N, hN⟩ := h i l
  refine ⟨(∏ j ∈ Finset.univ.erase i, D j) * N, ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm (D i), MvPolynomial.coe_mul,
    MvPolynomial.coe_mul, mul_assoc, hN]

/-- A common denominator for a finite list of slopes at most `σ`. -/
theorem common_atMost (hs : PrimeSet S) (x : S) (σ : ℝ) {I : Type} [Fintype I]
    (B : I → L → RowRing S) (h : ∀ i, SlopeAtMost x σ (B i)) :
    ∃ (D : MvPolynomial S K) (N : I → L → MvPolynomial S K), X x ∣ 1 - D ∧
      (∀ i l, (D : RowRing S) * B i l = N i l) ∧
      ∀ b ∈ D.support, logWeight hs x (log (x.val : ℝ) + σ) b ≤ 0 := by
  choose D clear sec cone using h
  choose N hN using fun i l => clears_prod B D clear i l
  refine ⟨∏ i, D i, N, dvd_one_sub_prod x D sec _, hN, ?_⟩
  suffices ∀ t : Finset I, ∀ b ∈ (∏ i ∈ t, D i).support,
      logWeight hs x (log (x.val : ℝ) + σ) b ≤ 0 from this _
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro b hb
    rw [Finset.prod_empty] at hb
    have : b = 0 := by
      by_contra ne
      exact mem_support_iff.mp hb (by rw [coeff_one, ite_eq_right (Ne.symm ne)])
    rw [this, map_zero]
  | @insert i t hi ih =>
    intro b hb
    rw [Finset.prod_insert hi] at hb
    have t' := mem_support_iff.mp hb
    rw [coeff_mul] at t'
    obtain ⟨⟨a, c⟩, mem, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero t'
    have eq : a + c = b := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
    rw [← eq, map_add]
    have h1 : logWeight hs x (log (x.val : ℝ) + σ) a ≤ 0 := by
      by_cases z : a = 0
      · rw [z, map_zero]
      · rw [logWeight_eq, sub_nonpos]
        exact cone i a (mem_support_iff.mpr (left_ne_zero_of_mul e)) z
    exact add_nonpos h1 (ih c (mem_support_iff.mpr (right_ne_zero_of_mul e)))

/-- A common denominator for a finite list of slopes smaller than `σ`. -/
theorem common_below (hs : PrimeSet S) (x : S) (σ : ℝ) {I : Type} [Fintype I]
    (B : I → L → RowRing S) (h : ∀ i, SlopeBelow x σ (B i)) :
    ∃ (D : MvPolynomial S K) (N : I → L → MvPolynomial S K),
      Slow x (logWeight hs x (log (x.val : ℝ) + σ)) D ∧
      ∀ i l, (D : RowRing S) * B i l = N i l := by
  choose D clear sec cone using h
  choose N hN using fun i l => clears_prod B D clear i l
  refine ⟨∏ i, D i, N, ?_, hN⟩
  suffices ∀ t : Finset I, Slow x (logWeight hs x (log (x.val : ℝ) + σ)) (∏ i ∈ t, D i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [Slow]
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact I4Contacto.slowMul x _ _ _ ((slow_iff hs x σ _).mpr ⟨sec i, cone i⟩) ih

/-- A list no nonzero combination of which has slope smaller than `σ` satisfies the fast
condition of the elimination argument. -/
theorem fastList (hs : PrimeSet S) (x : S) (σ : ℝ) {I : Type} [Fintype I]
    (B : I → L → RowRing S) (D : MvPolynomial S K) (N : I → L → MvPolynomial S K)
    (sec : X x ∣ 1 - D) (hN : ∀ i l, (D : RowRing S) * B i l = N i l)
    (top : ∀ c : I → K, c ≠ 0 → ¬ SlopeBelow x σ (fun l => ∑ i, c i • B i l)) :
    FastList x (logWeight hs x (log (x.val : ℝ) + σ)) D N := by
  intro w ⟨i, hi⟩ P slow d
  refine top w (fun z => hi (congrFun z i)) ⟨P, fun l => ?_, (slow_iff hs x σ P).mp slow⟩
  obtain ⟨Q, hQ⟩ := d l
  refine ⟨Q, ?_⟩
  have unit : IsUnit (D : RowRing S) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, (sectionPositive x sec).1]
    exact isUnit_one
  have clear : (D : RowRing S) * (∑ i, w i • B i l) =
      ((∑ i, w i • N i l : MvPolynomial S K) : RowRing S) := by
    simp only [Finset.mul_sum, mul_smul_comm, hN]
    change (∑ i, w i • I4Base.Operators.rowInclusion S (N i l)) =
      I4Base.Operators.rowInclusion S (∑ i, w i • N i l)
    simp only [map_sum, map_smul]
  apply unit.mul_left_cancel
  rw [mul_left_comm, clear, ← MvPolynomial.coe_mul, hQ, MvPolynomial.coe_mul]

/-- The extreme exponent of a nonempty list whose combinations all have slope `σ`. -/
theorem extreme_exponent (hs : PrimeSet S) (x : S) (σ : ℝ) {I : Type} [Fintype I] [Nonempty I]
    (B : I → L → RowRing S) (D : MvPolynomial S K) (N : I → L → MvPolynomial S K)
    (sec : X x ∣ 1 - D) (hN : ∀ i l, (D : RowRing S) * B i l = N i l)
    (cone : ∀ b ∈ D.support, logWeight hs x (log (x.val : ℝ) + σ) b ≤ 0)
    (top : ∀ c : I → K, c ≠ 0 → ¬ SlopeBelow x σ (fun l => ∑ i, c i • B i l)) :
    ∃ u : Expn S, 0 < u x ∧ logWeight hs x (log (x.val : ℝ) + σ) u = 0 := by
  by_contra! none
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine top (Pi.single i₀ 1) (fun z => one_ne_zero (α := K)
    (by simpa using congrFun z i₀)) ⟨D, fun l => ⟨N i₀ l, ?_⟩, sec, ?_⟩
  · have e : ∑ i, (Pi.single i₀ (1 : K) : I → K) i • B i l = B i₀ l := by
      rw [Finset.sum_eq_single i₀]
      · rw [Pi.single_eq_same, one_smul]
      · intro i _ ne
        rw [Pi.single_eq_of_ne ne, zero_smul]
      · simp
    change (D : RowRing S) * (∑ i, (Pi.single i₀ (1 : K) : I → K) i • B i l) = _
    rw [e]
    exact hN i₀ l
  · intro b hb ne
    have h1 := cone b hb
    have h2 := none b ((sectionPositive x sec).2 b hb ne)
    rw [logWeight_eq] at h1 h2
    exact sub_neg.mp (lt_of_le_of_ne h1 h2)

/-! ### Rotations by an element of `K` -/

/-- A root of unity of order `p^n` in `K`, as an element of the group of rotations. -/
theorem exists_rot {p n : ℕ} (hp : p.Prime) {ξ : K} (prim : IsPrimitiveRoot ξ (p ^ n)) :
    ∃ g : Rot p, rootVal p g = ξ :=
  ⟨⟨Units.mk0 ξ (prim.ne_zero (pow_pos hp.pos n).ne'), n, Units.ext
    (by rw [Units.val_pow_eq_pow_val]; exact prim.pow_eq_one)⟩, rfl⟩

/-! ### Lemma 5.5 -/

/-- **Lemma 5.5 (`incrementtests`).** `x` is the prime `p`, `B` are the symbols of the list
`f_*`: every entry has slope at most `σ`, and no nonzero combination has smaller slope. Suppose
`σ > 0` and put `β = p exp σ`. There is `δ > 0` such that for all sufficiently large `n` and every
`ξ` of order `p^n`, an identity `∑ A_i Δ_ξ f_{*,i} = A_0` with polynomials of degree smaller than
`δ β^n` forces all `A_i` to vanish.
Uses: none. -/
theorem increments (hS : PrimeSet S) (x : S) {σ : ℝ} (pos : 0 < σ) {I : Type} [Fintype I]
    (B : I → L → RowRing S) (le : ∀ i, SlopeAtMost x σ (B i))
    (top : ∀ c : I → K, c ≠ 0 → ¬ SlopeBelow x σ (fun l => ∑ i, c i • B i l)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ ξ : K, IsPrimitiveRoot ξ (x.val ^ n) →
      ∀ (A : I → Polynomial K) (A₀ : Polynomial K),
        (∀ i, ((A i).natDegree : ℝ) < δ * ((x.val : ℝ) * exp σ) ^ n) →
        (A₀.natDegree : ℝ) < δ * ((x.val : ℝ) * exp σ) ^ n →
        ∑ i, (A i : Series) * (PowerSeries.rescale ξ (action hS (B i)) - action hS (B i)) =
          (A₀ : Series) →
        (∀ i, A i = 0) ∧ A₀ = 0 := by
  have hp : x.val.Prime := hS _ x.property
  have xpos : (0 : ℝ) < x.val := by exact_mod_cast hp.pos
  rcases isEmpty_or_nonempty I with emp | ne
  · refine ⟨1, one_pos, 0, fun n _ ξ _ A A₀ _ _ rel => ⟨fun i => emp.elim i, ?_⟩⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty] at rel
    exact Polynomial.coe_eq_zero_iff.mp rel.symm
  · obtain ⟨D, N, sec, hN, cone⟩ := common_atMost hS x σ B le
    have fast := fastList hS x σ B D N sec hN top
    obtain ⟨u, pu, wu⟩ := extreme_exponent hS x σ B D N sec hN cone top
    obtain ⟨U, hU⟩ := sec
    have eD : 1 - X x * U = D := by rw [← hU, sub_sub_cancel]
    obtain ⟨δ, pδ, n₀, h⟩ := IncrementsAll.incrementtests_all hS x u (log (x.val : ℝ) + σ)
      (by linarith) wu pu U N (fun i => action hS (B i)) (fun i => action_zero hS (B i))
      (fun i => by rw [eD]; exact action_clear hS (B i) D (N i) (hN i))
      (by rw [eD]; exact cone) (by rw [eD]; exact fast)
    have base : exp (log (x.val : ℝ) + σ) = (x.val : ℝ) * exp σ := by
      rw [exp_add, exp_log xpos]
    rw [base] at h
    refine ⟨δ, pδ, n₀, fun n hn ξ prim A A₀ hA hA₀ rel => ?_⟩
    obtain ⟨g, rfl⟩ := exists_rot hp prim
    exact h n hn g prim A A₀ hA hA₀ rel

end

end CandidateI.Trace.Slopes
