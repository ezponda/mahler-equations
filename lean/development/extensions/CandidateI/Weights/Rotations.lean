import CandidateI.Weights.Values

/-!
# Corollary 16.10 (`valrotations`): rotations and dilations

* `corollary_16_10`: the printed corollary, at the complex point.
* `corollary_16_10_place`: the same formula at every contracting place (the sentence after the proof).
* `corollary_16_10_rank`: the rank modulo periodic weights, the displayed formula of the proof.
* `corollary_16_10_box`, `corollary_16_10_rotations`, `corollary_16_10_example`: the three displayed
  special cases: boxes `0 ≤ β_p ≤ D_p`, rotations alone (`L = 1`), and `S = {2,3,5}`, `D_p = 1`,
  `L = 30`, `M = 2`.

The proof follows the printed one: Fourier inversion over the `M`-th roots of unity, cells at each
prime, product cells, independence modulo periodic weights, count, Theorem B. It uses neither of
the external inputs (a), (b).
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI I4Contacto I4Descenso NumberField

variable {S : Alphabet}

/-- **Corollary 16.10** (Rotations and dilations; label `valrotations`). `S` is a finite set of primes
containing the prime divisors of `L`, and `E ⊂ ℕ^S` is finite and closed under coordinatewise
decrease. `Φ β z` is `Φ_β(z) = ∑_{n ≥ 1} ∏_{p : β_p > 0} ν_p(n)^{β_p} z^n`; the first clause says that
it converges absolutely in the open unit disc, which contains all the points `ζ α^m`, `m ≥ 1`.
`c p = ν_p(L)`, `e p = ν_p(M)`, `M₀ = M / ∏_{p ∈ S} p^{e_p}`, `κ p = K_p = p^{e_p} + c_p φ(p^{e_p})`;
`Nat.totient 1 = 1`. The roots of unity `ζ` are taken in `ℂ`.
Uses: none.
Difference: `E` may be empty (stronger). -/
theorem corollary_16_10 (hS : PrimeSet S) (L M : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hLS : ∀ q : ℕ, q.Prime → q ∣ L → q ∈ S) (E : Finset (S → ℕ))
    (down : ∀ β ∈ E, ∀ γ : S → ℕ, γ ≤ β → γ ∈ E) (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let Φ : (S → ℕ) → ℂ → ℂ := fun β z => ∑' n : ℕ, if n = 0 then 0 else
      (∏ p : S with 0 < β p, (n.factorization p : ℂ) ^ β p) * z ^ n
    let c : ℕ → ℕ := fun p => L.factorization p
    let e : ℕ → ℕ := fun p => M.factorization p
    let M₀ : ℕ := M / ∏ p ∈ S, p ^ e p
    let κ : ℕ → ℕ := fun p => p ^ e p + c p * Nat.totient (p ^ e p)
    (∀ (β : S → ℕ) (z : ℂ), ‖z‖ < 1 → Summable fun n : ℕ => ‖(if n = 0 then 0 else
      (∏ p : S with 0 < β p, (n.factorization p : ℂ) ^ β p) * z ^ n : ℂ)‖) ∧
    Algebra.trdeg K (IntermediateField.adjoin K
      {y : ℂ | ∃ β ∈ E, β ≠ 0 ∧ ∃ m, m ∣ L ∧ ∃ ζ : ℂ, ζ ^ M = 1 ∧ y = Φ β (ζ * embed α ^ m)}) =
      ((M₀ * ∑ β ∈ E with β ≠ 0, ∏ p : S with β p = 0, κ p : ℕ) : Cardinal) := by
  refine ⟨fun β z hz => Phi_summable hS embed β hz, ?_⟩
  obtain ⟨conv, rank, -, -⟩ := I6B.article_I_B hS (fun i : Entry L M E =>
    rotWeight (S := S) hL hM i.1.val i.2.1.val i.2.2.val) ⟨nz, lt⟩
  refine trdeg_values hS hL hM hLS E down α _ (fun i => ?_) rank
  have h := (conv i (embed α) lt).of_norm.hasSum
  unfold term at h
  simp only [PowerSeries.coeff_mk] at h
  exact h

/-- **Corollary 16.10 at a contracting place** (first sentence after the proof): the same formula for
every `α ≠ 0` in `K` and every place `v` with `|α|_v < 1`; the roots of unity are taken in the
evaluation field at `v`. The residue characteristic of `v` may divide `M`.
Uses: none.
Difference: the place may belong to any number field `F`, and may be infinite. -/
theorem corollary_16_10_place (hS : PrimeSet S) (L M : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hLS : ∀ q : ℕ, q.Prime → q ∣ L → q ∈ S) (E : Finset (S → ℕ))
    (down : ∀ β ∈ E, ∀ γ : S → ℕ, γ ≤ β → γ ∈ E) (α : K) (nz : α ≠ 0)
    (F : Type) [Field F] [NumberField F] (v : Place F) (φ : K →+* evaluationField v)
    (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    let Φ : (S → ℕ) → evaluationField v → evaluationField v := fun β z =>
      ∑' n : ℕ, if n = 0 then 0 else
        (∏ p : S with 0 < β p, (n.factorization p : evaluationField v) ^ β p) * z ^ n
    let c : ℕ → ℕ := fun p => L.factorization p
    let e : ℕ → ℕ := fun p => M.factorization p
    let M₀ : ℕ := M / ∏ p ∈ S, p ^ e p
    let κ : ℕ → ℕ := fun p => p ^ e p + c p * Nat.totient (p ^ e p)
    (∀ (β : S → ℕ) (z : evaluationField v), ‖z‖ < 1 → Summable fun n : ℕ =>
      ‖(if n = 0 then 0 else (∏ p : S with 0 < β p,
        (n.factorization p : evaluationField v) ^ β p) * z ^ n : evaluationField v)‖) ∧
    Algebra.trdeg K (IntermediateField.adjoin K
      {y : evaluationField v | ∃ β ∈ E, β ≠ 0 ∧ ∃ m, m ∣ L ∧
        ∃ ζ : evaluationField v, ζ ^ M = 1 ∧ y = Φ β (ζ * φ α ^ m)}) =
      ((M₀ * ∑ β ∈ E with β ≠ 0, ∏ p : S with β p = 0, κ p : ℕ) : Cardinal) := by
  let _ : Algebra K (evaluationField v) := φ.toAlgebra
  refine ⟨fun β z hz => Phi_summable hS φ β hz, ?_⟩
  obtain ⟨y, vals, rank, -⟩ := ValuePlace.corollary_15_4 (I6B.prime_bases hS) _ _ _
    (fun i : Entry L M E => rotWeight (S := S) hL hM i.1.val i.2.1.val i.2.2.val) α nz F v φ lt
  refine trdeg_values hS hL hM hLS E down α y (fun i => ?_) rank
  have h := (vals i).1
  unfold placeTerm at h
  simp only [PowerSeries.coeff_mk] at h
  exact h

/-- **The displayed rank in the proof of Corollary 16.10.** The dimension, modulo periodic sequences,
of the span of the coefficient sequences of the series `Φ_β(ζ z^m)`, `0 ≠ β ∈ E`, `m ∣ L`, `ζ^M = 1`:
the sequences `n ↦ 1_{m ∣ n} ζ^(n/m) ∏_p (ν_p(n) - ν_p(m))^{β_p}` (`n ≥ 1`). -/
theorem corollary_16_10_rank (hS : PrimeSet S) (L M : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hLS : ∀ q : ℕ, q.Prime → q ∣ L → q ∈ S) (E : Finset (S → ℕ))
    (down : ∀ β ∈ E, ∀ γ : S → ℕ, γ ≤ β → γ ∈ E) :
    let u : (S → ℕ) → ℕ → K → ℕ+ → K := fun β m ζ n => if m ∣ (n : ℕ) then ζ ^ ((n : ℕ) / m) *
      ∏ p : S, (((n : ℕ).factorization p : K) - (m.factorization p : K)) ^ β p else 0
    Module.finrank K (Submodule.span K ((perPos K).mkQ ''
      {f | ∃ β ∈ E, β ≠ 0 ∧ ∃ m, m ∣ L ∧ ∃ ζ : K, ζ ^ M = 1 ∧ f = u β m ζ})) =
      M / (∏ p ∈ S, p ^ M.factorization p) * ∑ β ∈ E with β ≠ 0, ∏ p : S with β p = 0,
        (p.val ^ M.factorization p + L.factorization p * Nat.totient (p.val ^ M.factorization p)) := by
  obtain ⟨ζ, hζ⟩ := MovedPoints.exists_primitive hM
  exact finrank_rot hS (Nat.pos_iff_ne_zero.1 hL) (Nat.pos_iff_ne_zero.1 hM) hLS hζ E down

/-! ### The special cases -/

/-- For a box, `∑_{0 ≠ β ≤ D} ∏_{β_p = 0} K_p + ∏ K_p = ∏ (K_p + D_p)`. -/
theorem box_sum (D k : S → ℕ) :
    (∑ β ∈ Fintype.piFinset (fun p => range (D p + 1)) with β ≠ 0, ∏ p : S with β p = 0, k p) +
      ∏ p, k p = ∏ p, (k p + D p) := by
  classical
  have h0 : (0 : S → ℕ) ∈ Fintype.piFinset fun p => range (D p + 1) :=
    Fintype.mem_piFinset.2 fun p => mem_range.2 (Nat.succ_pos _)
  have one (p : S) : ∑ j ∈ range (D p + 1), (if j = 0 then k p else 1) = k p + D p := by
    rw [Finset.sum_range_succ', ite_eq_left rfl, add_comm]
    simp
  have e : ∏ p, (k p + D p) =
      ∑ β ∈ Fintype.piFinset (fun p => range (D p + 1)), ∏ p : S with β p = 0, k p := by
    rw [← Finset.prod_congr rfl fun p _ => one p,
      Finset.prod_univ_sum (fun p => range (D p + 1)) fun p j => if j = 0 then k p else 1]
    exact Finset.sum_congr rfl fun β _ => (Finset.prod_filter _ _).symm
  rw [e, Finset.filter_ne', ← Finset.sum_erase_add _ _ h0]
  congr 1
  rw [Finset.prod_filter]
  exact Finset.prod_congr rfl fun p _ => (ite_eq_left rfl).symm

/-- **Boxes** (display after Corollary 16.10): for `E = {β : 0 ≤ β_p ≤ D_p}` the transcendence degree
is `M₀ (∏_p (K_p + D_p) - ∏_p K_p)`, products over `S`. The subtraction is in `ℕ`; it is not
truncated, since `K_p ≤ K_p + D_p`.
Uses: none. -/
theorem corollary_16_10_box (hS : PrimeSet S) (L M : ℕ) (hL : 1 ≤ L) (hM : 1 ≤ M)
    (hLS : ∀ q : ℕ, q.Prime → q ∣ L → q ∈ S) (D : S → ℕ) (α : K) (nz : α ≠ 0)
    (lt : ‖embed α‖ < 1) :
    let Φ : (S → ℕ) → ℂ → ℂ := fun β z => ∑' n : ℕ, if n = 0 then 0 else
      (∏ p : S with 0 < β p, (n.factorization p : ℂ) ^ β p) * z ^ n
    let M₀ : ℕ := M / ∏ p ∈ S, p ^ M.factorization p
    let κ : ℕ → ℕ := fun p =>
      p ^ M.factorization p + L.factorization p * Nat.totient (p ^ M.factorization p)
    Algebra.trdeg K (IntermediateField.adjoin K {y : ℂ | ∃ β : S → ℕ, β ≤ D ∧ β ≠ 0 ∧
      ∃ m, m ∣ L ∧ ∃ ζ : ℂ, ζ ^ M = 1 ∧ y = Φ β (ζ * embed α ^ m)}) =
      ((M₀ * (∏ p : S, (κ p + D p) - ∏ p : S, κ p) : ℕ) : Cardinal) := by
  intro Φ M₀ κ
  have mem (β : S → ℕ) : β ∈ Fintype.piFinset (fun p => range (D p + 1)) ↔ β ≤ D := by
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun p => by rw [mem_range, Nat.lt_succ_iff]
  have h := (corollary_16_10 hS L M hL hM hLS (Fintype.piFinset fun p => range (D p + 1))
    (fun β hβ γ hγ => (mem γ).2 (hγ.trans ((mem β).1 hβ))) α nz lt).2
  have sets : {y : ℂ | ∃ β : S → ℕ, β ≤ D ∧ β ≠ 0 ∧
      ∃ m, m ∣ L ∧ ∃ ζ : ℂ, ζ ^ M = 1 ∧ y = Φ β (ζ * embed α ^ m)} =
      {y : ℂ | ∃ β ∈ Fintype.piFinset (fun p => range (D p + 1)), β ≠ 0 ∧
        ∃ m, m ∣ L ∧ ∃ ζ : ℂ, ζ ^ M = 1 ∧ y = Φ β (ζ * embed α ^ m)} := by
    ext y
    exact exists_congr fun β => and_congr_left' (mem β).symm
  rw [sets]
  refine h.trans ?_
  rw [← box_sum D fun p => κ p, Nat.add_sub_cancel]

/-- **Rotations alone** (second display after Corollary 16.10): for `L = 1` and a box, the
transcendence degree of the values `Φ_β(ζ α)` is `M (∏_{p ∈ S} (1 + D_p / p^{ν_p(M)}) - 1)`, a
rational expression with a natural value `r`.
Uses: none. -/
theorem corollary_16_10_rotations (hS : PrimeSet S) (M : ℕ) (hM : 1 ≤ M) (D : S → ℕ) (α : K)
    (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let Φ : (S → ℕ) → ℂ → ℂ := fun β z => ∑' n : ℕ, if n = 0 then 0 else
      (∏ p : S with 0 < β p, (n.factorization p : ℂ) ^ β p) * z ^ n
    ∃ r : ℕ, (r : ℚ) = M * (∏ p : S, (1 + (D p : ℚ) / (p.val : ℚ) ^ M.factorization p) - 1) ∧
      Algebra.trdeg K (IntermediateField.adjoin K {y : ℂ | ∃ β : S → ℕ, β ≤ D ∧ β ≠ 0 ∧
        ∃ ζ : ℂ, ζ ^ M = 1 ∧ y = Φ β (ζ * embed α)}) = (r : Cardinal) := by
  intro Φ
  have h := corollary_16_10_box hS 1 M le_rfl hM
    (fun q hq d => absurd (Nat.dvd_one.1 d) hq.one_lt.ne') D α nz lt
  simp only [Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply, zero_mul, add_zero] at h
  have sets : {y : ℂ | ∃ β : S → ℕ, β ≤ D ∧ β ≠ 0 ∧ ∃ ζ : ℂ, ζ ^ M = 1 ∧ y = Φ β (ζ * embed α)} =
      {y : ℂ | ∃ β : S → ℕ, β ≤ D ∧ β ≠ 0 ∧
        ∃ m, m ∣ 1 ∧ ∃ ζ : ℂ, ζ ^ M = 1 ∧ y = Φ β (ζ * embed α ^ m)} := by
    ext y
    simp only [Set.mem_ofPred_eq, Nat.dvd_one, exists_eq_left, pow_one]
  rw [sets]
  refine ⟨_, ?_, h⟩
  have hM' : M ≠ 0 := by omega
  have le : ∏ p : S, p.val ^ M.factorization p ≤
      ∏ p : S, (p.val ^ M.factorization p + D p) :=
    Finset.prod_le_prod fun p _ => Nat.le_add_right _ _
  have e := rest_mul hS hM'
  rw [← Finset.prod_coe_sort S fun p => p ^ M.factorization p] at e
  have ne (p : S) : ((p.val : ℚ)) ^ M.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (hS p p.property).ne_zero)
  have split : ∏ p : S, ((p.val : ℚ) ^ M.factorization p + D p) =
      (∏ p : S, (p.val : ℚ) ^ M.factorization p) *
        ∏ p : S, (1 + (D p : ℚ) / (p.val : ℚ) ^ M.factorization p) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [mul_add, mul_one, mul_div_cancel₀ _ (ne p)]
  have e' : (rest S M : ℚ) * ∏ p : S, (p.val : ℚ) ^ M.factorization p = M := by
    exact_mod_cast e
  change ((rest S M * (∏ p : S, (p.val ^ M.factorization p + D p) -
    ∏ p : S, p.val ^ M.factorization p) : ℕ) : ℚ) = _
  rw [Nat.cast_mul, Nat.cast_sub le]
  push_cast
  rw [split, ← e']
  ring

/-- **The example after Corollary 16.10**: `S = {2,3,5}`, `D_p = 1`, `L = 30`, `M = 2`. There are
`7 · 8 · 2 = 112` triples `(β, m, ζ)`, and the transcendence degree is `24`.
Uses: none. -/
theorem corollary_16_10_example (α : K) (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    let S : Alphabet := {2, 3, 5}
    let Φ : (S → ℕ) → ℂ → ℂ := fun β z => ∑' n : ℕ, if n = 0 then 0 else
      (∏ p : S with 0 < β p, (n.factorization p : ℂ) ^ β p) * z ^ n
    ((Fintype.piFinset fun _ : S => range 2).filter fun β => β ≠ 0).card *
        (Nat.divisors 30).card * (Polynomial.nthRootsFinset 2 (1 : ℂ)).card = 112 ∧
      Algebra.trdeg K (IntermediateField.adjoin K {y : ℂ | ∃ β : S → ℕ, (∀ p, β p ≤ 1) ∧ β ≠ 0 ∧
        ∃ m, m ∣ 30 ∧ ∃ ζ : ℂ, ζ ^ 2 = 1 ∧ y = Φ β (ζ * embed α ^ m)}) = 24 := by
  intro S Φ
  have hS : PrimeSet S := by
    intro p hp
    simp only [S, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have fL (p : ℕ) (hp : p ∈ S) : (30 : ℕ).factorization p = 1 := by
    have h := fac_prod hS (fun _ => 1) p
    rw [ite_eq_left hp] at h
    have e : ∏ p ∈ S, p ^ 1 = 30 := by decide
    rwa [e] at h
  have fM (p : ℕ) : (2 : ℕ).factorization p = if p = 2 then 1 else 0 := by
    rw [Nat.prime_two.factorization, Finsupp.single_apply]
    simp only [eq_comm]
  constructor
  · have a : ((Fintype.piFinset fun _ : S => range 2).filter fun β => β ≠ 0).card = 7 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem, Fintype.card_piFinset]
      · have h8 : ∏ _ : S, (range 2).card = 8 := by decide
        omega
      · exact Fintype.mem_piFinset.2 fun _ => by simp
    have b : (Nat.divisors 30).card = 8 := by decide
    have c : (Polynomial.nthRootsFinset 2 (1 : ℂ)).card = 2 :=
      (Complex.isPrimitiveRoot_exp 2 two_ne_zero).card_nthRootsFinset
    rw [a, b, c]
  · have h := corollary_16_10_box hS 30 2 (by norm_num) (by norm_num) (fun q hq d => by
      have : q ∈ (30 : ℕ).primeFactors := Nat.mem_primeFactors.2 ⟨hq, d, by norm_num⟩
      have e : (30 : ℕ) = ∏ p ∈ S, p ^ 1 := by decide
      by_contra bad
      have f := fac_prod hS (fun _ => 1) q
      rw [← e, ite_eq_right bad] at f
      exact (hq.factorization_pos_of_dvd (by norm_num) d).ne' f) (fun _ => 1) α nz lt
    refine h.trans ?_
    have g1 : ∏ p ∈ S, p ^ (2 : ℕ).factorization p = 2 := by
      simp only [fM]
      decide
    have g2 (p : S) : (p : ℕ) ^ (2 : ℕ).factorization p + (30 : ℕ).factorization p *
        Nat.totient ((p : ℕ) ^ (2 : ℕ).factorization p) = if (p : ℕ) = 2 then 3 else 2 := by
      rw [fL p p.property, fM, one_mul]
      by_cases z : (p : ℕ) = 2
      · rw [ite_eq_left z, ite_eq_left z, z, pow_one, Nat.totient_two]
      · rw [ite_eq_right z, ite_eq_right z, pow_zero, Nat.totient_one]
    have g3 : ∏ p : S, ((if (p : ℕ) = 2 then 3 else 2) + 1) = 36 := by decide
    have g4 : ∏ p : S, (if (p : ℕ) = 2 then 3 else 2) = 12 := by decide
    simp only [g1, g2]
    rw [g3, g4]
    norm_num

end
end CandidateI.Weights
