import CandidateI.Weights.SeedValues
import CandidateI.Principal

/-!
# Article I, Corollary 16.12 (two seeds together)

`E_Θ(x) = ∑_{u ∈ ℕ^S} Θ(α^{s(u)}) x^u` for the two seeds `Θ(z) = z` and `Θ(z) = z / (1 - z)`, at a contracting
place `v`.

* `IsDerivativeFamily f D`: `D 0 = f` and `D (j + e_p)` is the partial derivative of `D j` in `x_p`, as a limit
  of difference quotients in the field of the place.
* `derivatives_unique`: the family of derivatives is unique.
* `support_two`, `support_one`: the dilations of the symbols `B_{λ,j}` satisfy the conditions of Theorem 2.8.
* `corollary_16_12`: the statement.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI ArticleI.Manuscript I4Base I4Contacto Filter Topology
open I4Descenso NumberField
open CandidateI.Thin.Final (listSupport)

variable {S : Alphabet}

/-! ### The derivatives at a place -/

section Family
variable {Ω : Type} [NormedField Ω]

/-- `D j = ∂_x^j f` for every `j ∈ ℕ^S`: `D 0 = f`, and `D (j + e_p)(x)` is the limit of the difference
quotients of `D j` at `x` in the variable `x_p`. -/
def IsDerivativeFamily (f : (S → Ω) → Ω) (D : (S → ℕ) → (S → Ω) → Ω) : Prop :=
  D 0 = f ∧ ∀ (j : S → ℕ) (p : S) (x : S → Ω),
    Tendsto (fun s => (D j (Function.update x p s) - D j x) / (s - x p)) (𝓝[≠] x p)
      (𝓝 (D (Function.update j p (j p + 1)) x))

theorem punctured_neBot {t : Ω} (t0 : t ≠ 0) (ht : ‖t‖ < 1) (x : Ω) : NeBot (𝓝[≠] x) := by
  have h : Tendsto (fun n : ℕ => x + t ^ n) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ht).const_add x
    · intro e
      exact pow_ne_zero n t0 (by simpa using e)
  exact h.neBot

/-- The derivatives are determined by the function. -/
theorem derivatives_unique {t : Ω} (t0 : t ≠ 0) (ht : ‖t‖ < 1) {f : (S → Ω) → Ω}
    {D D' : (S → ℕ) → (S → Ω) → Ω} (h : IsDerivativeFamily f D) (h' : IsDerivativeFamily f D') :
    D = D' := by
  classical
  have key : ∀ (n : ℕ) (j : S → ℕ), ∑ p, j p = n → D j = D' j := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have : j = 0 := funext fun p => (Finset.sum_eq_zero_iff.1 hj) p (mem_univ p)
      rw [this, h.1, h'.1]
    | succ n ih =>
      intro j hj
      obtain ⟨p, hp⟩ : ∃ p, j p ≠ 0 := by
        by_contra no
        push Not at no
        rw [Finset.sum_eq_zero fun p _ => no p] at hj
        exact Nat.succ_ne_zero n hj.symm
      let i : S → ℕ := Function.update j p (j p - 1)
      have e : Function.update i p (i p + 1) = j := by
        simp only [i, Function.update_self, Function.update_idem]
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hp), Function.update_eq_self]
      have hi : ∑ p, i p = n := by
        have h1 := Finset.add_sum_erase univ i (mem_univ p)
        have h2 := Finset.add_sum_erase univ j (mem_univ p)
        have h3 : ∑ q ∈ univ.erase p, i q = ∑ q ∈ univ.erase p, j q :=
          Finset.sum_congr rfl fun q hq => Function.update_of_ne (mem_erase.1 hq).1 _ _
        have h4 : i p = j p - 1 := Function.update_self ..
        omega
      have same := ih i hi
      funext x
      have l1 := h.2 i p x
      have l2 := h'.2 i p x
      rw [e] at l1 l2
      rw [same] at l1
      have := punctured_neBot t0 ht (x p)
      exact tendsto_nhds_unique l1 l2
  exact funext fun j => key _ j rfl

theorem derivSeries_family [CompleteSpace Ω] {c : (S →₀ ℕ) → Ω} (hc : Rapid c) :
    IsDerivativeFamily (fun x => ∑' u : S →₀ ℕ, c u * ∏ p, x p ^ u p) (derivSeries c) := by
  refine ⟨?_, fun j p x => derivSeries_tendsto hc j p x⟩
  funext x
  simp [derivSeries, dcoef]

end Family

/-! ### The dilations -/

/-- If `[X^a] B_{λ,j} ≠ 0` and `λ_p = 0` then `a_p = j_p`. -/
theorem exponent_eq {l : S → K} {j : S → ℕ} {a : S →₀ ℕ}
    (h : MvPowerSeries.coeff a (symb l j) ≠ 0) {p : S} (hp : l p = 0) : a p = j p := by
  rw [coeff_symb] at h
  have := Finset.prod_ne_zero_iff.1 h p (mem_univ p)
  rw [hp, dcoef_zero_left] at this
  by_contra ne
  exact this (ite_eq_right ne)

/-- If `a` and `j` agree outside `T`, the dilation `s(a)` is a bounded factor times `∏_{r ∈ T} r^{a_r}`. -/
theorem index_split (hS : PrimeSet S) (T : Finset S) (a : S →₀ ℕ) (j : S → ℕ)
    (h : ∀ r ∉ T, a r = j r) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ ∏ r : S, r.val ^ j r ∧ index S a = u * ∏ r ∈ T, r.val ^ a r := by
  classical
  have pos (r : S) (k : ℕ) : 0 < r.val ^ k := pow_pos (hS r r.property).pos k
  refine ⟨∏ r ∈ univ \ T, r.val ^ j r, Finset.prod_pos fun r _ => pos r _, ?_, ?_⟩
  · exact Nat.le_of_dvd (Finset.prod_pos fun r _ => pos r _)
      (Finset.prod_dvd_prod_of_subset _ _ _ (subset_univ _))
  · rw [index, ← Finset.prod_sdiff (subset_univ T)]
    congr 1
    exact Finset.prod_congr rfl fun r hr => by rw [h r (mem_sdiff.1 hr).2]

section Support
variable {I : Type} [Fintype I]

omit [Fintype I] in
theorem listSupport_vecSymb {Θ : I → Bool} {l : I → S → K} {j : I → S → ℕ} {s : ℕ}
    (h : s ∈ listSupport fun i => vecSymb (Θ i) (l i) (j i)) :
    ∃ (i : I) (a : S →₀ ℕ), MvPowerSeries.coeff a (symb (l i) (j i)) ≠ 0 ∧ s = index S a := by
  obtain ⟨i, k, a, ne, e⟩ := h
  refine ⟨i, a, ?_, e⟩
  change MvPowerSeries.coeff a (vecSymb (Θ i) (l i) (j i) k) ≠ 0 at ne
  unfold vecSymb at ne
  split_ifs at ne with hk
  · exact ne
  · exact absurd (map_zero _) ne

/-- A bound for the fixed factors of a finite list. -/
def cofactor (j : I → S → ℕ) : ℕ := 1 + ∑ i, ∏ r : S, r.val ^ j i r

theorem one_le_cofactor (j : I → S → ℕ) : 1 ≤ cofactor j := Nat.le_add_right 1 _

theorem le_cofactor (j : I → S → ℕ) (i : I) : ∏ r : S, r.val ^ j i r ≤ cofactor j :=
  (Finset.single_le_sum (f := fun i => ∏ r : S, r.val ^ j i r) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans (Nat.le_add_left _ _)

/-- Conditions (i) and (iii) of Theorem 2.8 for vectors supported on `{p, q}` or on one prime. -/
theorem support_two (hS : PrimeSet S) (Θ : I → Bool) (l : I → S → K) (j : I → S → ℕ) {p q : S}
    (ne : p ≠ q) (supp : ∀ i, (∀ r, l i r ≠ 0 → r = p ∨ r = q) ∨ ∃ r, ∀ r', l i r' ≠ 0 ↔ r' = r) :
    ∀ s ∈ listSupport fun i => vecSymb (Θ i) (l i) (j i),
      (s : ℝ) / ((p.val : ℝ) ^ s.factorization p * (q.val : ℝ) ^ s.factorization q) ≤ cofactor j ∨
      1 * Real.log s - cofactor j ≤ (s.factorization p : ℝ) * Real.log p ∨
      ∃ (i : S) (u k : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ cofactor j ∧ s = u * i.val ^ k := by
  classical
  intro s hs
  obtain ⟨i, a, ne0, rfl⟩ := listSupport_vecSymb hs
  rcases supp i with h | ⟨r, h⟩
  · left
    obtain ⟨u, -, le, e⟩ := index_split hS {p, q} a (j i) fun r hr => by
      refine exponent_eq ne0 (by_contra fun nz => ?_)
      rcases h r nz with rfl | rfl <;> simp at hr
    rw [indexFactor hS, indexFactor hS, e, Finset.prod_pair ne]
    have p0 : (p.val : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hS p p.property).ne_zero
    have q0 : (q.val : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hS q q.property).ne_zero
    push_cast
    rw [mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ p0) (pow_ne_zero _ q0))]
    exact_mod_cast le.trans (le_cofactor j i)
  · right; right
    obtain ⟨u, one, le, e⟩ := index_split hS {r} a (j i) fun r' hr => by
      refine exponent_eq ne0 (by_contra fun nz => hr ?_)
      exact mem_singleton.2 ((h r').1 nz)
    refine ⟨r, u, a r, one, by exact_mod_cast le.trans (le_cofactor j i), ?_⟩
    rw [e, Finset.prod_singleton]

omit [Fintype I] in
/-- For `S = {p}` every dilation is a power of `p`, which is condition (ii) of Theorem 2.8. -/
theorem support_one (hS : PrimeSet S) (Θ : I → Bool) (l : I → S → K) (j : I → S → ℕ) (p : S)
    (all : ∀ r : S, r = p) :
    ∀ s ∈ listSupport fun i => vecSymb (Θ i) (l i) (j i),
      1 * Real.log s - 0 ≤ (s.factorization p : ℝ) * Real.log p := by
  intro s hs
  obtain ⟨i, a, -, rfl⟩ := listSupport_vecSymb hs
  have e : index S a = p.val ^ a p :=
    Fintype.prod_eq_single p fun r hr => absurd (all r) hr
  rw [indexFactor hS, e, Nat.cast_pow, Real.log_pow, one_mul, sub_zero]

end Support

/-! ### The corollary -/

/-- The set `Λ` of Corollary 16.12: the nonzero vectors with support in `{p, q}` or with one nonzero
coordinate. -/
def jointVectors (p q : S) : Set (S → K) :=
  {l | l ≠ 0 ∧ ((∀ r, l r ≠ 0 → r = p ∨ r = q) ∨ ∃ r, ∀ r', l r' ≠ 0 ↔ r' = r)}

/-- The algebraic independence of the termwise differentiated series. -/
theorem joint_series (hS : PrimeSet S) (Λ : Set (S → K))
    (hΛ : (∃ p q : S, p ≠ q ∧ Λ = jointVectors p q) ∨ (S.card = 1 ∧ Λ = {l | l ≠ 0}))
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K fun i : Bool × (S → ℕ) × Λ =>
      derivSeries (seedCoeff S (φ α) i.1) i.2.1 fun p => φ (i.2.2.val p) := by
  intro alg
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  have : Fintype t := ht.fintype
  let Θ : t → Bool := fun i => i.val.1
  let j : t → S → ℕ := fun i => i.val.2.1
  let l : t → S → K := fun i => i.val.2.2.val
  have inj : Function.Injective fun i => (Θ i, l i, j i) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 (Prod.ext h.2.2 (Subtype.ext h.2.1)))
  let B : t → twoLabels → RowRing S := fun i => vecSymb (Θ i) (l i) (j i)
  have reg : ∀ i k, RegularOperator S (B i k) := fun i k => vecSymb_regular _ _ _ k
  -- the ideal of the values is generated by the affine forms of Theorem 2.1
  have main : (∀ i, l i ≠ 0) ∧ ∃ y : t → evaluationField v,
      (∀ i, Absolute φ (φ α) (Operators.action hS (B i)) (y i)) ∧
      RingHom.ker (MvPolynomial.aeval y : MvPolynomial t K →ₐ[K] evaluationField v).toRingHom =
        Ideal.span (Thin.Final.idealForms B α) := by
    rcases hΛ with ⟨p, q, ne, rfl⟩ | ⟨card, rfl⟩
    · refine ⟨fun i => i.val.2.2.property.1, ?_⟩
      have h := support_two hS Θ l j ne fun i => i.val.2.2.property.2
      obtain ⟨y, vals, -, ideal, -⟩ := Principal.theorem_8_1_face hS B reg p.val q.val p.property
        q.property (fun e => ne (Subtype.ext e)) 1 (cofactor j) one_pos
        (by exact_mod_cast one_le_cofactor j) (fun r : S => r.val)
        (fun r => (hS r r.property).one_lt) h α nz E v φ lt
      exact ⟨y, vals, ideal⟩
    · refine ⟨fun i => i.val.2.2.property, ?_⟩
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 card
      have mem : p ∈ S := hp ▸ mem_singleton_self p
      have all : ∀ r : S, r = ⟨p, mem⟩ := fun r => Subtype.ext (mem_singleton.1 (hp ▸ r.property))
      have h := support_one hS Θ l j ⟨p, mem⟩ all
      obtain ⟨y, vals, -, ideal, -⟩ := Principal.common_prime hS B reg p mem 1 0 one_pos h α nz E v φ lt
      exact ⟨y, vals, ideal⟩
  obtain ⟨nzl, y, vals, ideal⟩ := main
  have ai := independent_of_forms B α y ideal (vecSymb_independent Θ l j inj nzl)
  have e : y = fun i => derivSeries (seedCoeff S (φ α) (Θ i)) (j i) fun p => φ (l i p) :=
    funext fun i => (vals i).1.unique (derivative_hasSum hS φ lt (Θ i) (l i) (j i))
  rw [e] at ai
  exact ai

/-- **Corollary 16.12** (Two seeds together; label `jointseeds`). For `|S| ≥ 2`, distinct primes `p, q ∈ S`
and `Λ` the set of nonzero vectors with support in `{p, q}` or with one nonzero coordinate; for `|S| = 1`,
`Λ = K^S \ {0}`. `α ≠ 0` is algebraic and `v` is a contracting place. `f false` and `f true` are `E_Θ` for
`Θ(z) = z` and `Θ(z) = z / (1 - z)`, and `D Θ j = ∂_x^j E_Θ`. The derivatives exist, and their values at the
`λ ∈ Λ`, for both seeds together, are algebraically independent.
Uses: none.
Difference: the contracting place may belong to any number field `E`; the paper has `E = ℚ(α)`.
Difference: the derivatives are limits of difference quotients in the field of the place; they are unique
(`derivatives_unique`), so the statement for every `D` is the statement for the derivatives. -/
theorem corollary_16_12 (hS : PrimeSet S) (Λ : Set (S → K))
    (hΛ : (∃ p q : S, p ≠ q ∧ Λ = {l | l ≠ 0 ∧
        ((∀ r, l r ≠ 0 → r = p ∨ r = q) ∨ ∃ r, ∀ r', l r' ≠ 0 ↔ r' = r)}) ∨
      (S.card = 1 ∧ Λ = {l | l ≠ 0}))
    (α : K) (nz : α ≠ 0) (E : Type) [Field E] [NumberField E] (v : Place E)
    (φ : K →+* evaluationField v) (lt : ‖φ α‖ < 1) :
    let _ := φ.toAlgebra
    let f : Bool → (S → evaluationField v) → evaluationField v := fun Θ x =>
      ∑' u : S →₀ ℕ, (if Θ then φ α ^ index S u / (1 - φ α ^ index S u) else φ α ^ index S u) *
        ∏ p, x p ^ u p
    (∀ (Θ : Bool) (x : S → evaluationField v), Summable fun u : S →₀ ℕ =>
      ‖(if Θ then φ α ^ index S u / (1 - φ α ^ index S u) else φ α ^ index S u) *
        ∏ p, x p ^ u p‖) ∧
    (∃ D : Bool → (S → ℕ) → (S → evaluationField v) → evaluationField v,
      ∀ Θ, IsDerivativeFamily (f Θ) (D Θ)) ∧
    ∀ D : Bool → (S → ℕ) → (S → evaluationField v) → evaluationField v,
      (∀ Θ, IsDerivativeFamily (f Θ) (D Θ)) →
      AlgebraicIndependent K fun i : Bool × (S → ℕ) × Λ => D i.1 i.2.1 fun p => φ (i.2.2.val p) := by
  intro alg f
  have co (Θ : Bool) (u : S →₀ ℕ) :
      (if Θ then φ α ^ index S u / (1 - φ α ^ index S u) else φ α ^ index S u) =
        seedCoeff S (φ α) Θ u := by
    cases Θ <;> simp [seedCoeff]
  have fam (Θ : Bool) : IsDerivativeFamily (f Θ) (derivSeries (seedCoeff S (φ α) Θ)) := by
    have h := derivSeries_family (seedCoeff_rapid hS lt Θ)
    simp only [← co] at h
    exact h
  refine ⟨fun Θ x => ?_, ⟨_, fam⟩, fun D hD => ?_⟩
  · refine (derivSeries_summable (seedCoeff_rapid hS lt Θ) 0 x).congr fun u => ?_
    rw [co]
    simp [dcoef]
  · have t0 : φ α ≠ 0 := (map_ne_zero φ).2 nz
    have e (Θ : Bool) : D Θ = derivSeries (seedCoeff S (φ α) Θ) :=
      derivatives_unique t0 lt (hD Θ) (fam Θ)
    simp only [e]
    exact joint_series hS Λ hΛ α nz E v φ lt

/-- The example after Corollary 16.12, for three distinct primes `p, q, r` of `S` (in the paper `2, 3, 5`): the
vectors `(2, 7, 0)` and `(0, 0, 3)` belong to one set `Λ`, that of the pair `{p, q}`; `(1, 1, 1)` does not. -/
theorem example_16_12 (S : Alphabet) (p q r : S) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    (fun s => if s = p then 2 else if s = q then 7 else 0 : S → K) ∈ jointVectors p q ∧
    (fun s => if s = r then 3 else 0 : S → K) ∈ jointVectors p q ∧
    (fun _ => 1 : S → K) ∉ jointVectors p q := by
  refine ⟨⟨fun h => ?_, .inl fun s hs => ?_⟩, ⟨fun h => ?_, .inr ⟨r, fun s => ?_⟩⟩, ?_⟩
  · have := congrFun h p
    simp at this
  · by_contra no
    push Not at no
    simp [no.1, no.2] at hs
  · have := congrFun h r
    simp at this
  · by_cases h : s = r <;> simp [h]
  · rintro ⟨-, h | ⟨s, h⟩⟩
    · rcases h r one_ne_zero with e | e
      · exact pr e.symm
      · exact qr e.symm
    · exact pq (((h p).1 one_ne_zero).trans ((h q).1 one_ne_zero).symm)

end
end CandidateI.Weights
