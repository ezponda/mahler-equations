import CandidateII.Bridge.Functions
import CandidateII.Mixed.Constants56
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# The abstract, Corollary 1.1 and Corollary 1.2 of Article II with ordinary derivatives

The auxiliary fields and the embedding of `K` in an algebraic closure of `ℚ_ℓ` are supplied
(`ℚ̄_ℓ`, `𝔽̄_ℓ`, `CandidateII.Mixed.exists_embedding`), so only the printed data remain.

* `cor11_euler`, `cor11_ordinary`: Corollary 1.1 with Euler and with ordinary derivatives, for the
  formal solution over any algebraic closure `K` of `ℚ` with a map to `ℂ`.
* `cor12_euler`, `cor12_ordinary`, `cor12_values`: Corollary 1.2.
* `cor11_holomorphic`, `cor12_holomorphic`: the same over `K = ℚ̄ ⊂ ℂ` for functions holomorphic on
  the open unit disc, zero at the origin, that satisfy the printed equation on the disc.
* `abstract_holomorphic`: the first statement of the abstract, `q = 2`, `ℓ = 3`;
  `abstract_exists` gives the function `U`.
* `main_ordinary`: the independence assertion of the Main Theorem with ordinary derivatives in the
  argument.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

open II105 II106 II107 II177 Polynomial

/-- Positive labels prime to `q`. -/
abbrev CoprimeLabel (q : ℕ) := {n : ℕ // 0 < n ∧ Nat.Coprime n q}

section General
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ]

omit [CharZero K] in
theorem value_eq_fn (α : K) (f : PowerSeries K) (n j : ℕ) :
    II177.value α f n j = fn (theta^[j] f) (algebraMap K ℂ (α ^ n)) := by
  simp only [II177.value, fn, map_pow, pow_mul]

omit [CharZero K] in
theorem norm_pow_lt_one {α : K} (hz : ‖algebraMap K ℂ α‖ < 1) {n : ℕ} (hn : 0 < n) :
    ‖algebraMap K ℂ (α ^ n)‖ < 1 := by
  rw [map_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz hn.ne'

omit [CharZero K] in
theorem ne_zero_of_norm {α : K} (ha : 0 < ‖algebraMap K ℂ α‖) : α ≠ 0 := by
  rintro rfl
  simp at ha

/-- Euler and ordinary derivatives at powers of one point, with a further family `e`. -/
theorem at_powers_iff_with {κ ι : Type} (e : κ → ℂ) (f : ι → PowerSeries K) (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hf : ∀ i, Disc (f i)) {α : K} (ha : 0 < ‖algebraMap K ℂ α‖)
    (hz : ‖algebraMap K ℂ α‖ < 1) :
    AlgebraicIndependent K (Sum.elim e
        (fun u : ι × ℕ => II177.value α (f u.1) (n u.1) u.2)) ↔
      AlgebraicIndependent K (Sum.elim e
        (fun u : ι × ℕ => iteratedDeriv u.2 (fn (f u.1)) (algebraMap K ℂ α ^ n u.1))) := by
  have h := derivatives_iff_with e f (fun i => α ^ n i) hf
    (fun i => pow_ne_zero _ (ne_zero_of_norm ha)) (fun i => norm_pow_lt_one hz (hn i))
  simp_rw [value_eq_fn]
  simp only [map_pow] at h ⊢
  exact h

/-- Euler and ordinary derivatives at powers of one point. -/
theorem at_powers_iff {ι : Type} (f : ι → PowerSeries K) (n : ι → ℕ)
    (hn : ∀ i, 0 < n i) (hf : ∀ i, Disc (f i)) {α : K} (ha : 0 < ‖algebraMap K ℂ α‖)
    (hz : ‖algebraMap K ℂ α‖ < 1) :
    AlgebraicIndependent K (fun u : ι × ℕ => II177.value α (f u.1) (n u.1) u.2) ↔
      AlgebraicIndependent K
        (fun u : ι × ℕ => iteratedDeriv u.2 (fn (f u.1)) (algebraMap K ℂ α ^ n u.1)) := by
  have h := derivatives_iff f (fun i => α ^ n i) hf
    (fun i => pow_ne_zero _ (ne_zero_of_norm ha)) (fun i => norm_pow_lt_one hz (hn i))
  simp_rw [value_eq_fn]
  simp only [map_pow] at h ⊢
  exact h

omit [Algebra K ℂ] in
/-- The formal solution of Corollary 1.1 exists. -/
theorem exists_universal {q l : ℕ} [Fact l.Prime] (hq : 2 ≤ q) :
    ∃ f : PowerSeries K, scalar q l 1 hq (1 - X) 1 f := by
  have hl : l ≠ 1 := (Fact.out : l.Prime).ne_one
  have B : weight (universal l q) () ((1, 0) : K × K) l = 1 := by
    simp [weight, hl, universal, exampleData, liftInt, liftP]
  have A : weight (universal l q) () ((1, 0) : K × K) 1 = 1 - X := by
    simp [weight, universal, exampleData, liftInt, liftP]
  have h := (II177.unique (universal l q) () () ((1, 0) : K × K) hq rfl rfl rfl).exists
  rwa [A, B] at h

/-- Convergence of the solutions of Corollary 1.1. -/
theorem disc_universal {q l : ℕ} [Fact l.Prime] (hq : 2 ≤ q) {U : PowerSeries K}
    (hU : scalar q l 1 hq (1 - X) 1 U) : Disc U := by
  have hl : l ≠ 1 := (Fact.out : l.Prime).ne_one
  have B : weight (universal l q) () ((1, 0) : K × K) l = 1 := by
    simp [weight, hl, universal, exampleData, liftInt, liftP]
  have A : weight (universal l q) () ((1, 0) : K × K) 1 = 1 - X := by
    simp [weight, universal, exampleData, liftInt, liftP]
  refine disc_of_data (universal l q) hq () () (1, 0) rfl rfl rfl ?_
  rw [A, B]
  exact hU

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

omit [Algebra K ℂ] in
/-- The formal solutions of Corollary 1.2 exist. -/
theorem exists_family (c : Sites) (e : Exponents) : ∃ f : PowerSeries K,
    scalar 2 3 e.val (by decide)
      ((1 + 2 * X) * (∑ r ∈ Finset.range c.val, (X : K[X]) ^ r) ^ 2) (1 + X ^ c.val) f := by
  have B : weight many c ((1, 3) : K × K) 3 = 1 + X ^ c.val := by
    simp [weight, many, exampleData, liftInt, liftP]
  have A : weight many c ((1, 3) : K × K) 1 =
      (1 + 2 * X) * (∑ r ∈ Finset.range c.val, (X : K[X]) ^ r) ^ 2 := by
    simp [weight, many, exampleData, liftInt, liftP, sigmaP, Polynomial.map_sum, map_ofNat]
    ring
  have h := (II177.unique many c e ((1, 3) : K × K) (le_refl 2) rfl rfl rfl).exists
  rwa [A, B] at h

/-- Convergence of the solutions of Corollary 1.2. -/
theorem disc_family {f : Sites → Exponents → PowerSeries K} (hf : familyEq f) (c : Sites)
    (e : Exponents) : Disc (f c e) := by
  have B : weight many c ((1, 3) : K × K) 3 = 1 + X ^ c.val := by
    simp [weight, many, exampleData, liftInt, liftP]
  have A : weight many c ((1, 3) : K × K) 1 =
      (1 + 2 * X) * (∑ r ∈ Finset.range c.val, (X : K[X]) ^ r) ^ 2 := by
    simp [weight, many, exampleData, liftInt, liftP, sigmaP, Polynomial.map_sum, map_ofNat]
    ring
  refine disc_of_data many (by decide) c e (1, 3) rfl rfl rfl ?_
  rw [A, B]
  exact hf c e

variable [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]

/-- **Corollary 1.1**, Euler derivatives. -/
theorem cor11_euler {q l : ℕ} [Fact l.Prime] (hq : 2 ≤ q) (hql : Nat.Coprime q l) (α : K)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1) {U : PowerSeries K}
    (hU : scalar q l 1 hq (1 - X) 1 U) :
    AlgebraicIndependent K (fun u : CoprimeLabel q × ℕ => II177.value α U u.1.val u.2) := by
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) l
  exact cor11204 (C := AlgebraicClosure (ZMod l)) j α hq hql ha hz U hU

/-- **Corollary 1.1**, ordinary derivatives of the function on the disc. -/
theorem cor11_ordinary {q l : ℕ} [Fact l.Prime] (hq : 2 ≤ q) (hql : Nat.Coprime q l) (α : K)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1) {U : PowerSeries K}
    (hU : scalar q l 1 hq (1 - X) 1 U) :
    AlgebraicIndependent K
      (fun u : CoprimeLabel q × ℕ => iteratedDeriv u.2 (fn U) (algebraMap K ℂ α ^ u.1.val)) :=
  (at_powers_iff (fun _ : CoprimeLabel q => U) (fun n => n.val) (fun n => n.property.1)
    (fun _ => disc_universal hq hU) ha hz).mp (cor11_euler hq hql α ha hz hU)

/-- **Corollary 1.2**, Euler derivatives. -/
theorem cor12_euler (α : K) (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    {G : Sites → Exponents → PowerSeries K} (hG : familyEq G) :
    AlgebraicIndependent K (fun u : (Sites × Exponents × CoprimeLabel 2) × ℕ =>
      II177.value α (G u.1.1 u.1.2.1) u.1.2.2.val u.2) := by
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) 3
  have h := cor12204 (C := AlgebraicClosure (ZMod 3)) j α ha hz G hG
  exact h.comp (fun u : (Sites × Exponents × CoprimeLabel 2) × ℕ =>
      (⟨u.1.1, u.1.2.1, u.1.2.2, u.2⟩ : Label 2 (fun _ : Sites => Exponents)))
    (by
      rintro ⟨⟨a, b, c⟩, d⟩ ⟨⟨a', b', c'⟩, d'⟩ h
      simpa [and_assoc] using h)

/-- **Corollary 1.2**, ordinary derivatives of the functions on the disc. -/
theorem cor12_ordinary (α : K) (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    {G : Sites → Exponents → PowerSeries K} (hG : familyEq G) :
    AlgebraicIndependent K (fun u : (Sites × Exponents × CoprimeLabel 2) × ℕ =>
      iteratedDeriv u.2 (fn (G u.1.1 u.1.2.1)) (algebraMap K ℂ α ^ u.1.2.2.val)) :=
  (at_powers_iff (fun i : Sites × Exponents × CoprimeLabel 2 => G i.1 i.2.1) (fun i => i.2.2.val)
    (fun i => i.2.2.property.1) (fun i => disc_family hG i.1 i.2.1) ha hz).mp
    (cor12_euler α ha hz hG)

/-- **Corollary 1.2**, last sentence: the values at `2/3`. -/
theorem cor12_values {G : Sites → Exponents → PowerSeries K} (hG : familyEq G) :
    AlgebraicIndependent K (fun u : Sites × Exponents => fn (G u.1 u.2) (2 / 3)) := by
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) 3
  have h := evaluated204 (C := AlgebraicClosure (ZMod 3)) j G hG
  convert h using 1
  funext u
  rw [value_eq_fn]
  simp [map_ofNat]

end General

/-! ### The Main Theorem with ordinary derivatives in the argument -/

section Main
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [Fact l.Prime]
  {I : Type} {G : I → Type} {C : Type} [Field C] [IsAlgClosed C] [CharP C l]
  [NormedAlgebra ℚ_[l] L] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
  [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L]
  [Algebra K ℂ] [∀ i, Nonempty (G i)]

/-- The independence assertion of the Main Theorem for the values
`(∂^j/∂z^j F^{[r,s]})(α^n)`, `(n,q) = 1`, under the pivot condition. -/
theorem main_ordinary (t : Data l q I G) (N : I → Set (K × K)) (j : K →+* L) (α : K)
    (hq : 2 ≤ q) (hql : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (piv : ∀ b, pivot t N α 0 b) :
    AlgebraicIndependent K (fun z : Index q G N =>
      iteratedDeriv z.val.2.2.2.1 (fn (hassePair z.val.2.2.2.2.1 z.val.2.2.2.2.2 (F z.val.1 z.val.2.1)))
        (algebraMap K ℂ α ^ z.val.2.2.1)) := by
  have h := (II204.main204 t N j α hq hql test ha hz nodes F sol).1 piv
  let ι := {y : Σ b : Block N, G b.1 × ℕ × ℕ × ℕ // 0 < y.2.2.1 ∧ Nat.Coprime y.2.2.1 q}
  let e : ι × ℕ → Index q G N := fun u =>
    ⟨⟨u.1.val.1, u.1.val.2.1, u.1.val.2.2.1, u.2, u.1.val.2.2.2.1, u.1.val.2.2.2.2⟩, u.1.property⟩
  let e' : Index q G N → ι × ℕ := fun z =>
    (⟨⟨z.val.1, z.val.2.1, z.val.2.2.1, z.val.2.2.2.2.1, z.val.2.2.2.2.2⟩, z.property⟩, z.val.2.2.2.1)
  have he : Function.Injective e := Function.LeftInverse.injective (g := e') (fun _ => rfl)
  have he' : Function.Injective e' := Function.LeftInverse.injective (g := e) (fun _ => rfl)
  have h1 : AlgebraicIndependent K (fun u : ι × ℕ => II177.value α
      (hassePair u.1.val.2.2.2.1 u.1.val.2.2.2.2 (F u.1.val.1 u.1.val.2.1)) u.1.val.2.2.1 u.2) := by
    convert h.comp e he using 1
    funext u
    simp only [II177.value, Function.comp_def, II106.valAt, e, pow_zero, one_mul]
  have h2 := (at_powers_iff
    (fun i : ι => hassePair i.val.2.2.2.1 i.val.2.2.2.2 (F i.val.1 i.val.2.1))
    (fun i => i.val.2.2.1) (fun i => i.property.1)
    (fun i => disc_of_solves t hq (sol i.val.1 i.val.2.1) _ _) ha hz).mp h1
  exact h2.comp e' he'

end Main

/-! ### Holomorphic solutions over the algebraic numbers in `ℂ` -/

section Printed

/-- The field `K = ℚ̄ ⊂ ℂ` of the article. -/
abbrev Qbar := algebraicClosure ℚ ℂ

instance : IsAlgClosed Qbar := IsAlgClosure.isAlgClosed ℚ

theorem iteratedDeriv_congr {U V : ℂ → ℂ} (h : Set.EqOn U V (Metric.ball 0 1)) (j : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1) : iteratedDeriv j U z = iteratedDeriv j V z :=
  h.iteratedDeriv_of_isOpen Metric.isOpen_ball j (show z ∈ Metric.ball 0 1 by simpa using hz)

/-- **Corollary 1.1** as printed, with ordinary derivatives, for the holomorphic solution. -/
theorem cor11_holomorphic {q l : ℕ} (hl : l.Prime) (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (Metric.ball 0 1)) (h0 : U 0 = 0)
    (he : ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ q) + U (z ^ (q * l)))
    {α : ℂ} (alg : IsAlgebraic ℚ α) (hα : α ≠ 0) (hz : ‖α‖ < 1) :
    AlgebraicIndependent Qbar
      (fun u : CoprimeLabel q × ℕ => iteratedDeriv u.2 U (α ^ u.1.val)) := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨f, hf⟩ := exists_universal (K := Qbar) (l := l) hq
  have eqU := eqOn_fn hf (disc_universal hq hf) hU h0 (fun z hz => by
    rw [he z hz]
    simp
    ring)
  let a : Qbar := ⟨α, mem_algebraicClosure_iff.mpr alg⟩
  have h := cor11_ordinary hq hql a (by simpa [a] using hα) hz hf
  convert h using 1
  funext u
  refine iteratedDeriv_congr eqU u.2 ?_
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz u.1.property.1.ne'

/-- **First statement of the abstract.** `U` is holomorphic on the open unit disc, `U(0) = 0` and
`U(z) = z/(1-z) + (1-z) U(z²) + U(z⁶)` there. For every nonzero algebraic `α` in the disc the values
of `U` and of all its derivatives at `α, α³, α⁵, …` are algebraically independent over `ℚ̄`. -/
theorem abstract_holomorphic {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (Metric.ball 0 1))
    (h0 : U 0 = 0) (he : ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ 2) + U (z ^ 6))
    {α : ℂ} (alg : IsAlgebraic ℚ α) (hα : α ≠ 0) (hz : ‖α‖ < 1) :
    AlgebraicIndependent Qbar
      (fun u : {n : ℕ // Odd n} × ℕ => iteratedDeriv u.2 U (α ^ u.1.val)) := by
  have h := cor11_holomorphic Nat.prime_three (le_refl 2) (by decide) hU h0 he alg hα hz
  exact h.comp (fun u : {n : ℕ // Odd n} × ℕ =>
      ((⟨u.1.val, u.1.property.pos, Nat.coprime_two_right.mpr u.1.property⟩ : CoprimeLabel 2), u.2))
    (by
      rintro ⟨⟨a, ha⟩, i⟩ ⟨⟨b, hb⟩, j⟩ h
      simpa using h)

/-- The function of the abstract exists. -/
theorem abstract_exists : ∃ U : ℂ → ℂ, DifferentiableOn ℂ U (Metric.ball 0 1) ∧ U 0 = 0 ∧
    ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ 2) + U (z ^ 6) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨f, hf⟩ := exists_universal (K := Qbar) (l := 3) (le_refl 2)
  have hd := disc_universal (le_refl 2) hf
  refine ⟨fn f, differentiableOn_fn hd, by rw [fn_zero, hf.1, map_zero], fun z hz => ?_⟩
  rw [fn_equation hf hd hz]
  simp
  ring

/-- **Corollary 1.2** as printed, with ordinary derivatives, for the holomorphic solutions; the
second part is its last sentence. -/
theorem cor12_holomorphic {G : Sites → Exponents → ℂ → ℂ}
    (hG : ∀ c e, DifferentiableOn ℂ (G c e) (Metric.ball 0 1)) (h0 : ∀ c e, G c e 0 = 0)
    (he : ∀ (c : Sites) (e : Exponents) (z : ℂ), ‖z‖ < 1 → G c e z = z / (1 - z) ^ e.val +
      (1 + 2 * z) * (∑ r ∈ Finset.range c.val, z ^ r) ^ 2 * G c e (z ^ 2) +
      (1 + z ^ c.val) * G c e (z ^ 6)) :
    (∀ {α : ℂ}, IsAlgebraic ℚ α → α ≠ 0 → ‖α‖ < 1 →
      AlgebraicIndependent Qbar (fun u : (Sites × Exponents × {n : ℕ // Odd n}) × ℕ =>
        iteratedDeriv u.2 (G u.1.1 u.1.2.1) (α ^ u.1.2.2.val))) ∧
    AlgebraicIndependent Qbar (fun u : Sites × Exponents => G u.1 u.2 (2 / 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  choose f hf using exists_family (K := Qbar)
  have hfam : familyEq f := hf
  have eqG (c : Sites) (e : Exponents) : Set.EqOn (G c e) (fn (f c e)) (Metric.ball 0 1) :=
    eqOn_fn (hf c e) (disc_family hfam c e) (hG c e) (h0 c e) (fun z hz => by
      rw [he c e z hz]
      simp [map_ofNat]
      ring)
  refine ⟨fun {α} alg hα hz => ?_, ?_⟩
  · let a : Qbar := ⟨α, mem_algebraicClosure_iff.mpr alg⟩
    have h := (cor12_ordinary a (by simpa [a] using hα) hz hfam).comp
      (fun u : (Sites × Exponents × {n : ℕ // Odd n}) × ℕ =>
        ((u.1.1, u.1.2.1, (⟨u.1.2.2.val, u.1.2.2.property.pos,
          Nat.coprime_two_right.mpr u.1.2.2.property⟩ : CoprimeLabel 2)), u.2))
      (by
        rintro ⟨⟨a, b, c⟩, d⟩ ⟨⟨a', b', c'⟩, d'⟩ h
        simpa [Subtype.ext_iff] using h)
    convert h using 1
    funext u
    refine iteratedDeriv_congr (eqG _ _) u.2 ?_
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz u.1.2.2.property.pos.ne'
  · convert cor12_values hfam using 1
    funext u
    refine eqG _ _ ?_
    rw [mem_ball_zero_iff]
    norm_num

end Printed

end CandidateII.Bridge
