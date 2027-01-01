import CandidateI.Width

/-!
# A multiple in two monomials (Article I-R9, Proposition `twoforms`, (i) ⇒ (iii))

Let `Δ ∈ k[X_σ]` be nonzero and suppose that the exponent vectors of `Δ` span a
`ℚ`-space of dimension at most two. We construct a nonzero polynomial
`R₀ = Q(X^{a₁}, X^{a₂})`, `Q ∈ k[Y, Y']`, which is a multiple of `Δ`. This is the
algebraic step of the proof of (i) ⇒ (iii) in Proposition `twoforms`:

* every exponent `a` of `Δ` has a positive multiple in `ℤ a₁ + ℤ a₂`
  (`exists_multiple`, from `a ∈ span_ℚ {a₁, a₂}`), with `a₁, a₂` in the support
  of `Δ` (`exists_pair`);
* hence `X^a` is algebraic over the subalgebra `k[X^{a₁}, X^{a₂}]`
  (`isAlgebraic_monomial`), and so is `Δ` (`isAlgebraic_of_forall`: algebraic
  elements over a domain form a subalgebra);
* a nonzero algebraic element of a domain divides a nonzero element of the
  base (`IsAlgebraic.exists_nonzero_dvd`), which is the constant term `R₀` of a
  polynomial relation, as in the printed proof (`exists_dvd_aeval`).

The printed proof uses the minimal polynomial over the field
`K(X^{a₁}, X^{a₂})` and clears denominators; here the relation is taken
directly over the domain `K[X^{a₁}, X^{a₂}]`, which gives the same `R₀`.
The file depends on Mathlib and `CandidateI.Width` only.
-/

set_option autoImplicit false

namespace CandidateI.Algebraic

open MvPolynomial Module

variable {σ k : Type*} [Field k]

/-- The two monomials `X^{a₁}, X^{a₂}`, indexed by `Fin 2`. -/
noncomputable def pairMon (a₁ a₂ : σ →₀ ℕ) : Fin 2 → MvPolynomial σ k :=
  ![monomial a₁ 1, monomial a₂ 1]

/-- The subalgebra `k[X^{a₁}, X^{a₂}]` of `k[X_σ]`, as the range of the
evaluation `Q ↦ Q(X^{a₁}, X^{a₂})`. -/
noncomputable abbrev sub (a₁ a₂ : σ →₀ ℕ) : Subalgebra k (MvPolynomial σ k) :=
  (aeval (pairMon (k := k) a₁ a₂)).range

theorem aeval_monomial_pair (a₁ a₂ : σ →₀ ℕ) (c : Fin 2 →₀ ℕ) (x : k) :
    aeval (pairMon (k := k) a₁ a₂) (monomial c x) = monomial (c 0 • a₁ + c 1 • a₂) x := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [pairMon, Matrix.cons_val_zero, Matrix.cons_val_one, monomial_pow, one_pow,
    monomial_mul_monomial, mul_one, algebraMap_eq, C_mul_monomial]

theorem mem_sub (a₁ a₂ : σ →₀ ℕ) (m n : ℕ) :
    monomial (m • a₁ + n • a₂) (1 : k) ∈ sub a₁ a₂ := by
  refine ⟨monomial (Finsupp.single 0 m + Finsupp.single 1 n) 1, ?_⟩
  change aeval (pairMon (k := k) a₁ a₂) _ = _
  rw [aeval_monomial_pair]
  simp

/-- If `m a + (p' a₁ + q' a₂) = p a₁ + q a₂` with `m > 0`, then `X^a` is algebraic
over `k[X^{a₁}, X^{a₂}]`: `(X^a)^m` is a root of `X^{p'a₁+q'a₂} Y - X^{pa₁+qa₂}`. -/
theorem isAlgebraic_monomial {a a₁ a₂ : σ →₀ ℕ} {m p p' q q' : ℕ} (hm : 0 < m)
    (h : m • a + (p' • a₁ + q' • a₂) = p • a₁ + q • a₂) :
    IsAlgebraic (sub (k := k) a₁ a₂) (monomial a (1 : k)) := by
  let r₁ : sub (k := k) a₁ a₂ := ⟨_, mem_sub a₁ a₂ p' q'⟩
  let r₂ : sub (k := k) a₁ a₂ := ⟨_, mem_sub a₁ a₂ p q⟩
  have h₁ : r₁ ≠ 0 := by
    intro e
    have : (r₁ : MvPolynomial σ k) = 0 := by rw [e]; rfl
    exact (monomial_eq_zero.not.mpr one_ne_zero) this
  refine IsAlgebraic.of_pow hm ⟨Polynomial.C r₁ * Polynomial.X - Polynomial.C r₂, ?_, ?_⟩
  · intro e
    have := congrArg (fun P => Polynomial.coeff P 1) e
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      Polynomial.coeff_zero] at this
    exact h₁ (by simpa using this)
  · rw [map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.aeval_C]
    change (r₁ : MvPolynomial σ k) * monomial a 1 ^ m - (r₂ : MvPolynomial σ k) = 0
    simp only [r₁, r₂, monomial_pow, one_pow, monomial_mul_monomial, mul_one]
    rw [add_comm, h, sub_self]

/-- A polynomial all of whose monomials are algebraic over `k[X^{a₁}, X^{a₂}]` is
algebraic over it. -/
theorem isAlgebraic_of_forall {a₁ a₂ : σ →₀ ℕ} (Δ : MvPolynomial σ k)
    (h : ∀ a ∈ Δ.support, IsAlgebraic (sub (k := k) a₁ a₂) (monomial a (1 : k))) :
    IsAlgebraic (sub (k := k) a₁ a₂) Δ := by
  change Δ ∈ Subalgebra.algebraicClosure (sub (k := k) a₁ a₂) (MvPolynomial σ k)
  rw [Δ.as_sum]
  refine Subalgebra.sum_mem _ fun a ha => ?_
  rw [← mul_one (Δ.coeff a), ← C_mul_monomial]
  refine Subalgebra.mul_mem _ ?_ (h a ha)
  have hc : C (Δ.coeff a) ∈ sub (k := k) a₁ a₂ := ⟨C (Δ.coeff a), by simp⟩
  exact Subalgebra.algebraMap_mem _ (⟨_, hc⟩ : sub (k := k) a₁ a₂)

/-- **The algebraic step of `twoforms` (i) ⇒ (iii).** If every monomial of a
nonzero `Δ` is algebraic over `k[X^{a₁}, X^{a₂}]`, there is `Q ∈ k[Y, Y']` with
`R₀ = Q(X^{a₁}, X^{a₂}) ≠ 0` and `Δ ∣ R₀`. -/
theorem exists_dvd_aeval {a₁ a₂ : σ →₀ ℕ} {Δ : MvPolynomial σ k} (hΔ : Δ ≠ 0)
    (h : ∀ a ∈ Δ.support, IsAlgebraic (sub (k := k) a₁ a₂) (monomial a (1 : k))) :
    ∃ Q : MvPolynomial (Fin 2) k,
      aeval (pairMon (k := k) a₁ a₂) Q ≠ 0 ∧ Δ ∣ aeval (pairMon (k := k) a₁ a₂) Q := by
  obtain ⟨r, hr, hd⟩ :=
    (isAlgebraic_of_forall Δ h).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hΔ)
  obtain ⟨Q, hQ⟩ := r.2
  have hQ' : aeval (pairMon (k := k) a₁ a₂) Q = (r : MvPolynomial σ k) := hQ
  refine ⟨Q, ?_, ?_⟩
  · rw [hQ']
    exact fun e => hr (Subtype.ext e)
  · rw [hQ']
    exact hd

/-- A rational relation `a ∈ span_ℚ {a₁, a₂}` gives a positive multiple of `a` in
`ℤ a₁ + ℤ a₂`, written with natural numbers. -/
theorem exists_multiple {a a₁ a₂ : σ →₀ ℕ}
    (h : Width.vec a ∈ Submodule.span ℚ {Width.vec a₁, Width.vec a₂}) :
    ∃ m p p' q q' : ℕ, 0 < m ∧ m • a + (p' • a₁ + q' • a₂) = p • a₁ + q • a₂ := by
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.mp h
  let P : ℤ := x.num * y.den
  let Q : ℤ := y.num * x.den
  have hx : ((x.den * y.den : ℕ) : ℚ) * x = P := by
    have := Rat.mul_den_eq_num x
    push_cast [P]
    rw [← this]
    ring
  have hy : ((x.den * y.den : ℕ) : ℚ) * y = Q := by
    have := Rat.mul_den_eq_num y
    push_cast [Q]
    rw [← this]
    ring
  refine ⟨x.den * y.den, P.toNat, (-P).toNat, Q.toNat, (-Q).toNat,
    Nat.mul_pos x.den_pos y.den_pos, ?_⟩
  have hP : ((P.toNat : ℕ) : ℚ) - (((-P).toNat : ℕ) : ℚ) = P := by
    exact_mod_cast Int.toNat_sub_toNat_neg P
  have hQ : ((Q.toNat : ℕ) : ℚ) - (((-Q).toNat : ℕ) : ℚ) = Q := by
    exact_mod_cast Int.toNat_sub_toNat_neg Q
  ext s
  have hs := congrFun hxy s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Width.vec] at hs
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  have key : ((x.den * y.den : ℕ) : ℚ) * (a s : ℚ) + (((-P).toNat : ℕ) : ℚ) * (a₁ s : ℚ) +
      (((-Q).toNat : ℕ) : ℚ) * (a₂ s : ℚ) =
      ((P.toNat : ℕ) : ℚ) * (a₁ s : ℚ) + ((Q.toNat : ℕ) : ℚ) * (a₂ s : ℚ) := by
    have e1 : ((P.toNat : ℕ) : ℚ) = P + (((-P).toNat : ℕ) : ℚ) := by linarith
    have e2 : ((Q.toNat : ℕ) : ℚ) = Q + (((-Q).toNat : ℕ) : ℚ) := by linarith
    rw [e1, e2, ← hx, ← hy, ← hs]
    ring
  exact_mod_cast (by linarith [key] : ((x.den * y.den : ℕ) : ℚ) * (a s : ℚ) +
    ((((-P).toNat : ℕ) : ℚ) * (a₁ s : ℚ) + (((-Q).toNat : ℕ) : ℚ) * (a₂ s : ℚ)) =
      ((P.toNat : ℕ) : ℚ) * (a₁ s : ℚ) + ((Q.toNat : ℕ) : ℚ) * (a₂ s : ℚ))

/-- In a `ℚ`-space, a nonempty finite set spanning a space of dimension at most
two lies in the span of two of its elements. -/
theorem exists_pair {V : Type*} [AddCommGroup V] [Module ℚ V] {s : Set V} (hs : s.Finite)
    (hne : s.Nonempty) (h : finrank ℚ (Submodule.span ℚ s) ≤ 2) :
    ∃ u ∈ s, ∃ v ∈ s, s ⊆ Submodule.span ℚ {u, v} := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℚ s
  have hbf : b.Finite := hs.subset hbs
  have := hbf.fintype
  have hcard : b.toFinset.card ≤ 2 := by
    rw [← finrank_span_set_eq_card hli, hspan]
    exact h
  have hsb : s ⊆ Submodule.span ℚ (b.toFinset : Set V) := by
    rw [Set.coe_toFinset, hspan]
    exact Submodule.subset_span
  obtain ⟨w, hw⟩ := hne
  have hcases : b.toFinset.card = 0 ∨ b.toFinset.card = 1 ∨ b.toFinset.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty, Submodule.span_empty] at hsb
    refine ⟨w, hw, w, hw, fun z hz => ?_⟩
    rw [(Submodule.mem_bot ℚ).mp (hsb hz)]
    exact Submodule.zero_mem _
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    have hub : u ∈ s := hbs (Set.mem_toFinset.mp (hu ▸ Finset.mem_singleton_self u))
    refine ⟨u, hub, u, hub, fun z hz => ?_⟩
    have := hsb hz
    rw [hu, Finset.coe_singleton] at this
    exact Submodule.span_mono (by simp) this
  · obtain ⟨u, v, -, huv⟩ := Finset.card_eq_two.mp h2
    have hub : u ∈ s := hbs (Set.mem_toFinset.mp (huv ▸ by simp))
    have hvb : v ∈ s := hbs (Set.mem_toFinset.mp (huv ▸ by simp))
    refine ⟨u, hub, v, hvb, fun z hz => ?_⟩
    have := hsb hz
    rwa [huv, Finset.coe_pair] at this

/-- **`twoforms` (i) ⇒ (iii), algebraic form.** If `Δ ≠ 0` and the exponent
vectors of `Δ` span a space of dimension at most two, there are exponents `a₁, a₂`
and `Q ∈ k[Y, Y']` such that `R₀ = Q(X^{a₁}, X^{a₂})` is nonzero and divisible by
`Δ`. Either `a₁, a₂` are nonzero exponents of `Δ`, or `Δ` is a nonzero constant
and `Q = 1`. -/
theorem twoMonomial_multiple [Fintype σ] {Δ : MvPolynomial σ k} (hΔ : Δ ≠ 0)
    (hd : finrank ℚ (Submodule.span ℚ (Width.vec '' (Δ.support : Set (σ →₀ ℕ)))) ≤ 2) :
    ∃ a₁ a₂ : σ →₀ ℕ, ∃ Q : MvPolynomial (Fin 2) k,
      aeval (pairMon (k := k) a₁ a₂) Q ≠ 0 ∧ Δ ∣ aeval (pairMon (k := k) a₁ a₂) Q ∧
      ((a₁ ∈ Δ.support ∧ a₂ ∈ Δ.support ∧ a₁ ≠ 0 ∧ a₂ ≠ 0) ∨ Q = 1) := by
  classical
  by_cases hz : ∀ a ∈ Δ.support, a = 0
  · -- `Δ` is a nonzero constant, hence a unit
    have h0 : Δ.coeff 0 ≠ 0 := by
      obtain ⟨a, ha⟩ := support_nonempty.mpr hΔ
      have := hz a ha
      subst this
      exact mem_support_iff.mp ha
    have hC : Δ = C (Δ.coeff 0) := by
      ext a
      rw [coeff_C]
      by_cases ha : a = 0
      · subst ha; simp
      · simp only [Ne.symm ha, ite_false]
        exact notMem_support_iff.mp fun hm => ha (hz a hm)
    refine ⟨0, 0, 1, by simp, ?_, Or.inr rfl⟩
    rw [map_one, hC]
    exact ((IsUnit.mk0 _ h0).map C).dvd
  simp only [not_forall] at hz
  obtain ⟨a₀, ha₀, ne₀⟩ := hz
  let s : Set (σ → ℚ) := Width.vec '' {a | a ∈ Δ.support ∧ a ≠ 0}
  have hsf : s.Finite := (Δ.support.finite_toSet.subset fun a ha => ha.1).image _
  have hsle : Submodule.span ℚ s ≤
      Submodule.span ℚ (Width.vec '' (Δ.support : Set (σ →₀ ℕ))) :=
    Submodule.span_mono (Set.image_mono fun a ha => ha.1)
  obtain ⟨u, ⟨a₁, ha₁, rfl⟩, v, ⟨a₂, ha₂, rfl⟩, huv⟩ :=
    exists_pair hsf ⟨_, a₀, ⟨ha₀, ne₀⟩, rfl⟩ ((Submodule.finrank_mono hsle).trans hd)
  have alg : ∀ a ∈ Δ.support, IsAlgebraic (sub (k := k) a₁ a₂) (monomial a (1 : k)) := by
    intro a ha
    have hmem : Width.vec a ∈ Submodule.span ℚ {Width.vec a₁, Width.vec a₂} := by
      by_cases a0 : a = 0
      · subst a0; rw [Width.vec_zero]; exact Submodule.zero_mem _
      · exact huv ⟨a, ⟨ha, a0⟩, rfl⟩
    obtain ⟨m, p, p', q, q', hm, e⟩ := exists_multiple hmem
    exact isAlgebraic_monomial hm e
  obtain ⟨Q, hQ, hdvd⟩ := exists_dvd_aeval hΔ alg
  exact ⟨a₁, a₂, Q, hQ, hdvd, Or.inl ⟨ha₁.1, ha₂.1, ha₁.2, ha₂.2⟩⟩

/-- The exponents of `Q(X^{a₁}, X^{a₂})` lie in `ℕ a₁ + ℕ a₂`. -/
theorem support_aeval_pair (a₁ a₂ : σ →₀ ℕ) (Q : MvPolynomial (Fin 2) k) :
    ∀ a ∈ (aeval (pairMon (k := k) a₁ a₂) Q).support, ∃ m n : ℕ, a = m • a₁ + n • a₂ := by
  classical
  intro a ha
  rw [Q.as_sum, map_sum] at ha
  obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp (support_sum ha)
  rw [aeval_monomial_pair] at hc
  exact ⟨c 0, c 1, Finset.mem_singleton.mp (support_monomial_subset hc)⟩

end CandidateI.Algebraic
