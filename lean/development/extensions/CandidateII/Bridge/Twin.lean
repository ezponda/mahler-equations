import CandidateII.Bridge.Corollaries

/-!
# Constant and variable weights at one point: infinite families (Article II, Sections 1.6 and 5.3)

`CandidateII.Mixed.mixed_weights_complex` is Theorem 5.6 for finite lists of constant equations.

* `mixed_family`: its assertion (ii) for a family of constant equations indexed by any type, with
  distinct weight operators, together with all observations of the Main Theorem.
* `mixed_family_universal`: the case in which the variable equation is that of Corollary 1.1, with
  ordinary derivatives of `U`.
* `twin_example`: the example of Section 1.6: `q = 2`, `ℓ = 3`,
  `W_a(z) = z/(1-z) + a W_a(z²) + W_a(z⁶)` for `a = 1, 4, 7, …`. The numbers `W_a(α^n)`, all such `a` and
  all odd `n`, are algebraically independent together with the values and derivatives of `U` at the
  odd powers of `α`.
* `worked_holomorphic`: the ranks `3`, `2` of the worked example of Section 1 and the ranks `5`, `4`
  after adjoining `W_1(α)`, `W_4(α)`, for holomorphic solutions.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

open II105 II106 II107 CandidateII.Mixed

/-- Independence of a family with an infinite first index follows from that of its finite
subfamilies. -/
theorem of_finite_blocks {k E A B Y : Type} [Field k] [Field E] [Algebra k E] (x : A × B → E)
    (y : Y → E) (h : ∀ (r : ℕ) (i : Fin r → A), Function.Injective i →
      AlgebraicIndependent k (Sum.elim (fun u : Fin r × B => x (i u.1, u.2)) y)) :
    AlgebraicIndependent k (Sum.elim x y) := by
  classical
  apply algebraicIndependent_of_finite_type
  intro T hT
  let s : Finset A := hT.toFinset.biUnion (fun z => Sum.elim (fun u => {u.1}) (fun _ => ∅) z)
  have hs : ∀ u, Sum.inl u ∈ T → u.1 ∈ s := fun u hu =>
    Finset.mem_biUnion.mpr ⟨Sum.inl u, hT.mem_toFinset.mpr hu, by simp⟩
  let i : Fin s.card → A := fun a => (s.equivFin.symm a).val
  have hi : Function.Injective i := Subtype.val_injective.comp s.equivFin.symm.injective
  let g : T → (Fin s.card × B) ⊕ Y := fun z => match z with
    | ⟨Sum.inl u, hu⟩ => Sum.inl (s.equivFin ⟨u.1, hs u hu⟩, u.2)
    | ⟨Sum.inr v, _⟩ => Sum.inr v
  have hg : Function.Injective g := by
    rintro ⟨u | u, ha⟩ ⟨v | v, hb⟩ hab
    · have := Sum.inl.inj hab
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at this
      exact Subtype.ext (congrArg Sum.inl (Prod.ext this.1 this.2))
    · simp [g] at hab
    · simp [g] at hab
    · have := Sum.inr.inj hab
      exact Subtype.ext (congrArg Sum.inr this)
  convert (h _ i hi).comp g hg using 1
  funext z
  rcases z with ⟨u | u, hz⟩
  · simp [g, i]
  · rfl

section General
variable {l q : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [IsAlgClosed K] [Algebra K ℂ]

/-- **Theorem 5.6 (ii) for infinite families** at an infinite place, with a common embedding `j` for
the nodes of the variable equations. -/
theorem mixed_family {I : Type} {G : I → Type} {L C : Type} [NormedField L] [NormedAlgebra ℚ_[l] L]
    [Field C] [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
    [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)] (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (hq : 2 ≤ q) (hql : Nat.Coprime q l) (test : tests C t)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (nodes : ∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1)
    (F : ∀ b : Block N, G b.1 → Germ K) (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (piv : ∀ b, pivot t N α 0 b) {A : Type} (E : A → ConstEq l q)
    (inj : Function.Injective (fun a => (E a).symbol)) :
    AlgebraicIndependent K (Sum.elim
      (fun u : A × Label q => ev (W q (E u.1).symbol : ArithmeticFunction K)
        (algebraMap K ℂ α ^ u.2.val))
      (II106.valAt (q := q) N α F 0)) :=
  of_finite_blocks _ _ (fun r i hi =>
    ((mixed_weights_complex (C := C) t N j α hq hql test ha hz nodes F sol r (fun a => E (i a))).2
      (inj.comp hi)).2 piv)

/-- The values of any family of constant equations with distinct weight operators at the powers
`α^n`, `q ∤ n`, and the values of all ordinary derivatives of the solution `U` of Corollary 1.1 at the
powers `α^n`, `(n,q) = 1`, are algebraically independent together. -/
theorem mixed_family_universal (hq : 2 ≤ q) (hql : Nat.Coprime q l) (α : K)
    (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1) {U : PowerSeries K}
    (hU : II177.scalar q l 1 hq (1 - Polynomial.X) 1 U) {A : Type} (E : A → ConstEq l q)
    (inj : Function.Injective (fun a => (E a).symbol)) :
    AlgebraicIndependent K (Sum.elim
      (fun u : A × Label q => ev (W q (E u.1).symbol : ArithmeticFunction K)
        (algebraMap K ℂ α ^ u.2.val))
      (fun u : CoprimeLabel q × ℕ =>
        iteratedDeriv u.2 (fn U) (algebraMap K ℂ α ^ u.1.val))) := by
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) l
  have hl : l ≠ 1 := (Fact.out : l.Prime).ne_one
  let t := II177.universal l q
  let x : K × K := (1, 0)
  have B : weight t () x l = 1 := by
    simp [t, x, weight, hl, II177.universal, II177.exampleData, II177.liftInt, liftP]
  have A' : weight t () x 1 = 1 - Polynomial.X := by
    simp [t, x, weight, II177.universal, II177.exampleData, II177.liftInt, liftP]
  obtain ⟨F, hF, -⟩ := II107.unique t () x () hq
  have eU : hassePair 0 0 F = U := by
    have h := II177.ofSolves t () () x hq rfl rfl rfl F hF
    rw [A', B] at h
    exact II177.scalar_unique _ _ _ hq _ _ _ _ h hU
  have test : tests (AlgebraicClosure (ZMod l)) t :=
    II175.prop28 t hq hql (II177.easyOne (AlgebraicClosure (ZMod l)) hq hql)
  have h := mixed_family t (II177.nodes x) j α hq hql test ha hz
    (by rintro i y (rfl : y = x); simp [x]) (fun _ _ => F)
    (by rintro ⟨i, ⟨y, hy⟩⟩ g; change y = x at hy; subst hy; exact hF)
    (II177.longPivot t x α hq (fun _ => rfl) (by intro i n _; rw [B]; simp)) E inj
  let co : CoprimeLabel q × ℕ → Index q (fun _ : Unit => Unit) (II177.nodes x) :=
    fun u => II177.coord x ⟨(), (), u.1, u.2⟩
  have hco : Function.Injective co := by
    intro u v huv
    have := II177.coordInj (q := q) (G := fun _ : Unit => Unit) x huv
    simpa [Prod.ext_iff] using this
  have h1 := h.comp (Sum.map id co) (Sum.map_injective.mpr ⟨Function.injective_id, hco⟩)
  rw [Sum.elim_comp_map] at h1
  refine (at_powers_iff_with _ (fun _ : CoprimeLabel q => U) (fun n => n.val) (fun n => n.property.1)
    (fun _ => disc_universal hq hU) ha hz).mp ?_
  have hy : (fun u : CoprimeLabel q × ℕ => II177.value α U u.1.val u.2) =
      II106.valAt (q := q) (II177.nodes x) α (fun _ _ => F) 0 ∘ co := by
    funext u
    simp only [II177.value, Function.comp_def, II106.valAt, co, II177.coord, pow_zero, one_mul, eU]
  rw [hy]
  exact h1

end General

/-! ### The example -/

/-- The constant equation `W = z/(1-z) + a W(z²) + W(z⁶)`, `a ≡ 1` modulo `3`. -/
def twinEq (a : {a : ℕ // a % 3 = 1}) : ConstEq 3 2 where
  a := a.val
  b := 1
  I := ∅
  c := fun _ => 0
  unit_a := by
    refine ⟨?_, by simp⟩
    rw [Rat.num_natCast, Int.natAbs_natCast]
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by have := a.property; omega)).symm
  unit_b := by norm_num
  letters := by simp
  integral := by simp

theorem twinEq_symbol (a : {a : ℕ // a % 3 = 1}) :
    (twinEq a).symbol = Finsupp.single 1 (a.val : ℚ) + Finsupp.single 3 1 := by
  simp [ConstEq.symbol, twinEq]

theorem twinEq_injective : Function.Injective (fun a => (twinEq a).symbol) := by
  intro a b h
  have h1 := congrArg (fun f : ℕ →₀ ℚ => f 1) h
  simp only [twinEq_symbol, Finsupp.add_apply, Finsupp.single_apply] at h1
  exact Subtype.ext (by simpa using h1)

/-- The value of the formal solution is the value of the holomorphic solution. -/
theorem twin_value {K : Type} [Field K] [CharZero K] [Algebra K ℂ] (a : {a : ℕ // a % 3 = 1})
    {w : ℂ → ℂ} (hw : DifferentiableOn ℂ w (Metric.ball 0 1)) (h0 : w 0 = 0)
    (he : ∀ z, ‖z‖ < 1 → w z = z / (1 - z) + a.val * w (z ^ 2) + w (z ^ 6)) {z : ℂ} (hz : ‖z‖ < 1) :
    w z = ev (W 2 (twinEq a).symbol : ArithmeticFunction K) z := by
  let f : ArithmeticFunction K := W 2 (twinEq a).symbol
  have hf : Disc (toSeries f) := by
    intro v hv
    have := ((polyBounded_W (K := K) (Ω := ℂ) (le_refl 2) (twinEq a).symbol).summable hv).norm
    simpa [toSeries, f] using this
  have hfn (v : ℂ) : fn (toSeries f) v = Mixed.ev f v := by
    simp [fn, Mixed.ev, toSeries]
  have eqn (v : ℂ) (hv : ‖v‖ < 1) :
      Mixed.ev f v = v / (1 - v) + a.val * Mixed.ev f (v ^ 2) + Mixed.ev f (v ^ 6) := by
    have h := ev_sol (K := K) (Ω := ℂ) (le_refl 2) (twinEq a).symbol polyBounded_theta hv
    rw [ev_theta hv] at h
    have hsub : (twinEq a).symbol.support.erase 0 ⊆ {1, 3} := by
      intro d hd
      have hd' := (twinEq a).mem_support (Finset.mem_of_mem_erase hd)
      simpa [twinEq] using hd'
    rw [Finset.sum_subset hsub (fun d _ hd => by
      by_cases h0 : d = 0
      · simp [h0]
      · have : (twinEq a).symbol d = 0 := by
          by_contra hne
          exact hd (Finset.mem_erase.mpr ⟨h0, Finsupp.mem_support_iff.mpr hne⟩)
        rw [op_apply, this]
        simp)] at h
    rw [Finset.sum_pair (by decide)] at h
    have hs : (sol 2 (twinEq a).symbol Mixed.theta : ArithmeticFunction K) = f := rfl
    rw [hs] at h
    rw [h]
    simp only [op_apply, twinEq_symbol, Finsupp.add_apply, Finsupp.single_apply]
    simp
    ring
  have key := eq_zero_of_homogeneous (m := 2) (n := 6) (le_refl 2) (by decide)
    (a := fun _ => (a.val : ℂ)) (b := fun _ => 1) (W := fun v => w v - fn (toSeries f) v)
    (M := max (a.val : ℝ) 1) (fun _ _ => by simp) (fun _ _ => by simp)
    (hw.sub (differentiableOn_fn hf)) (by simp [h0, fn_zero, toSeries])
    (fun v hv => by
      rw [he v hv, hfn, hfn, hfn, eqn v hv]
      ring) hz
  rw [sub_eq_zero.mp key, hfn]

/-- **The example of Section 1.6.** `U` is the function of the abstract, `W_a` (`a = 1, 4, 7, …`) is
holomorphic on the disc, `W_a(0) = 0` and `W_a(z) = z/(1-z) + a W_a(z²) + W_a(z⁶)`. For every nonzero
algebraic `α` in the disc the numbers `W_a(α^n)`, all `a` and all odd `n`, and the numbers `U^{(j)}(α^n)`,
all `j ≥ 0` and all odd `n`, are algebraically independent over `ℚ̄`. -/
theorem twin_example {U : ℂ → ℂ} (hU : DifferentiableOn ℂ U (Metric.ball 0 1))
    (hU0 : U 0 = 0) (heU : ∀ z, ‖z‖ < 1 → U z = z / (1 - z) + (1 - z) * U (z ^ 2) + U (z ^ 6))
    {w : {a : ℕ // a % 3 = 1} → ℂ → ℂ} (hw : ∀ a, DifferentiableOn ℂ (w a) (Metric.ball 0 1))
    (hw0 : ∀ a, w a 0 = 0)
    (hew : ∀ a z, ‖z‖ < 1 → w a z = z / (1 - z) + a.val * w a (z ^ 2) + w a (z ^ 6))
    {α : ℂ} (alg : IsAlgebraic ℚ α) (hα : α ≠ 0) (hz : ‖α‖ < 1) :
    AlgebraicIndependent Qbar (Sum.elim
      (fun u : {a : ℕ // a % 3 = 1} × {n : ℕ // Odd n} => w u.1 (α ^ u.2.val))
      (fun u : {n : ℕ // Odd n} × ℕ => iteratedDeriv u.2 U (α ^ u.1.val))) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨f, hf⟩ := exists_universal (K := Qbar) (l := 3) (le_refl 2)
  have eqU := eqOn_fn hf (disc_universal (le_refl 2) hf) hU hU0 (fun z hz => by
    rw [heU z hz]
    simp
    ring)
  let a : Qbar := ⟨α, mem_algebraicClosure_iff.mpr alg⟩
  have h := mixed_family_universal (le_refl 2) (by decide) a (by simpa [a] using hα) hz hf twinEq
    twinEq_injective
  have small (n : ℕ) (hn : Odd n) : ‖α ^ n‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hn.pos.ne'
  let g1 : {a : ℕ // a % 3 = 1} × {n : ℕ // Odd n} → {a : ℕ // a % 3 = 1} × Label 2 :=
    fun u => (u.1, ⟨u.2.val, u.2.property.pos, u.2.property.not_two_dvd_nat⟩)
  let g2 : {n : ℕ // Odd n} × ℕ → CoprimeLabel 2 × ℕ :=
    fun u => (⟨u.1.val, u.1.property.pos, Nat.coprime_two_right.mpr u.1.property⟩, u.2)
  have h1 : Function.Injective g1 := by
    rintro ⟨a, ⟨n, hn⟩⟩ ⟨b, ⟨m, hm⟩⟩ h
    simpa [g1] using h
  have h2 : Function.Injective g2 := by
    rintro ⟨⟨n, hn⟩, i⟩ ⟨⟨m, hm⟩, j⟩ h
    simpa [g2] using h
  have h3 := h.comp (Sum.map g1 g2) (Sum.map_injective.mpr ⟨h1, h2⟩)
  rw [Sum.elim_comp_map] at h3
  convert h3 using 2
  · funext u
    exact twin_value (K := Qbar) u.1 (hw u.1) (hw0 u.1) (hew u.1) (small _ u.2.property)
  · funext u
    exact iteratedDeriv_congr eqU u.2 (small _ u.1.property)

/-! ### Adjoining two constant equations to the worked example -/

section Worked
open II178 (Eqn V degree)
variable {K : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [Algebra K ℂ]

/-- For the solution `f` of the worked example of Section 1 (`F_{1,224/79}`), adjoining the values at
`α` of two constant equations with distinct weight operators raises by two the transcendence degree of
`K(F(α), F(α⁴), F(α³⁶))`. -/
theorem worked_adjoin (α : K) (ha : 0 < ‖algebraMap K ℂ α‖) (hz : ‖algebraMap K ℂ α‖ < 1)
    (f : PowerSeries K) (hf : Eqn f) (E : Fin 2 → ConstEq 3 2)
    (inj : Function.Injective (fun i => (E i).symbol)) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim
      (fun i : Fin 2 => Mixed.ev (W 2 (E i).symbol : ArithmeticFunction K) (algebraMap K ℂ α))
      ![V f α, V f (α ^ 4), V f (α ^ 36)]))) = degree f α + 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) 3
  let t := II178.coupled
  let x := II178.node K
  obtain ⟨F, hF, -⟩ := II107.unique t () x () (le_refl 2)
  have eF : hassePair 0 0 F = f := by
    have h := II177.ofSolves t () () x (le_refl 2) rfl rfl rfl F hF
    rw [II178.short, II178.long] at h
    exact II177.scalar_unique _ _ _ (le_refl 2) _ _ _ _ h hf
  have hql : Nat.Coprime 2 3 := by decide
  have test : tests (AlgebraicClosure (ZMod 3)) t :=
    II175.prop28 t (le_refl 2) hql (II178.easy (AlgebraicClosure (ZMod 3)))
  have T := mixed_weights_complex (C := AlgebraicClosure (ZMod 3)) t (II177.nodes x) j α (le_refl 2)
    hql test ha hz (by rintro i y (rfl : y = x); exact II178.allowed j) (fun _ _ => F)
    (by rintro ⟨i, ⟨y, hy⟩⟩ g; change y = x at hy; subst hy; exact hF) 2 E
  let z : Fin 3 → Index 2 (fun _ : Unit => Unit) (II177.nodes x) := ![
    II177.coord x ⟨(), (), ⟨1, by decide⟩, 0⟩, II177.coord x ⟨(), (), ⟨1, by decide⟩, 0⟩,
    II177.coord x ⟨(), (), ⟨9, by decide⟩, 0⟩]
  have key := (T.1 2 (fun i => (i, 1)) (fun _ => one_pos) 3 z ![0, 2, 2]).2
  have e1 : (fun i : Fin 2 => wValue ℂ E α i 1) = fun i : Fin 2 =>
      Mixed.ev (W 2 (E i).symbol : ArithmeticFunction K) (algebraMap K ℂ α) := by
    funext i
    rw [wValue, pow_one]
  have e2 : (fun i : Fin 3 => II181.valAt (q := 2) (II177.nodes x) ℂ α (fun _ _ => F) (![0, 2, 2] i)
      (z i)) = ![V f α, V f (α ^ 4), V f (α ^ 36)] := by
    funext i
    fin_cases i <;>
      simp [z, II181.valAt, II177.coord, V, II177.value, eF, ← pow_mul]
  have ind : AlgebraicIndependent K (fun i : Fin 2 => wValue ℂ E α i 1) :=
    (T.2 inj).1.comp (fun i : Fin 2 => (i, (⟨1, by decide⟩ : Label 2)))
      (fun a b h => (Prod.ext_iff.mp h).1)
  dsimp only at key
  rw [e1, e2] at key
  rw [e1] at ind
  rw [key, add_comm]
  congr 1
  exact_mod_cast II178.rankInd _ ind

/-- Adjoining `W_1(α)` and `W_4(α)` raises the two transcendence degrees of the worked example from
`3` (at `2/3`) and `2` (at `-1/2`) to `5` and `4`. -/
theorem worked_adjoin_numbers (f : PowerSeries K) (hf : Eqn f) :
    let w : Fin 2 → K → ℂ := fun i β => Mixed.ev (W 2 (twinEq (![⟨1, rfl⟩, ⟨4, rfl⟩] i)).symbol :
      ArithmeticFunction K) (algebraMap K ℂ β)
    let d : K → Cardinal := fun β => Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      (Sum.elim (fun i => w i β) ![V f β, V f (β ^ 4), V f (β ^ 36)])))
    d (2 / 3) = 5 ∧ d (-1 / 2) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j⟩ := Mixed.exists_embedding (K := K) 3
  have num := II178.numbers204 (C := AlgebraicClosure (ZMod 3)) j f hf
  have inj : Function.Injective (fun i : Fin 2 =>
      (twinEq (![⟨1, rfl⟩, ⟨4, rfl⟩] i)).symbol) := by
    refine twinEq_injective.comp (g := fun a => (twinEq a).symbol) ?_
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  have h1 := worked_adjoin (2 / 3 : K) (by norm_num [map_ofNat, norm_div, Complex.norm_ofNat])
    (by norm_num [map_ofNat, norm_div, Complex.norm_ofNat]) f hf _ inj
  have h2 := worked_adjoin (-1 / 2 : K) (by norm_num [map_ofNat, norm_div, Complex.norm_ofNat])
    (by norm_num [map_ofNat, norm_div, Complex.norm_ofNat]) f hf _ inj
  rw [num.1] at h1
  rw [num.2] at h2
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩

end Worked

section WorkedPrinted
open II178 (Eqn V)

/-- **The two rank statements of Section 1 as printed**, for holomorphic functions on the disc:
`F = F_{1,224/79}` of the worked example, and the solutions `W_1`, `W_4` of the constant equations. The
transcendence degree of `F(α), F(α⁴), F(α³⁶)` is `3` at `2/3` and `2` at `-1/2`; adjoining `W_1(α)` and
`W_4(α)` gives `5` and `4`. -/
theorem worked_holomorphic {F W₁ W₄ : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1))
    (hF0 : F 0 = 0)
    (heF : ∀ z, ‖z‖ < 1 → F z = z / (1 - z) + (1 + 224 / 79 * z) * F (z ^ 2) + (1 + z) * F (z ^ 6))
    (hW₁ : DifferentiableOn ℂ W₁ (Metric.ball 0 1)) (hW₁0 : W₁ 0 = 0)
    (heW₁ : ∀ z, ‖z‖ < 1 → W₁ z = z / (1 - z) + W₁ (z ^ 2) + W₁ (z ^ 6))
    (hW₄ : DifferentiableOn ℂ W₄ (Metric.ball 0 1)) (hW₄0 : W₄ 0 = 0)
    (heW₄ : ∀ z, ‖z‖ < 1 → W₄ z = z / (1 - z) + 4 * W₄ (z ^ 2) + W₄ (z ^ 6)) :
    let d : Set ℂ → Cardinal := fun S => Algebra.trdeg Qbar (IntermediateField.adjoin Qbar S)
    let list : ℂ → Set ℂ := fun α => {F α, F (α ^ 4), F (α ^ 36)}
    (d (list (2 / 3)) = 3 ∧ d (list (-1 / 2)) = 2) ∧
      d ({W₁ (2 / 3), W₄ (2 / 3)} ∪ list (2 / 3)) = 5 ∧
      d ({W₁ (-1 / 2), W₄ (-1 / 2)} ∪ list (-1 / 2)) = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨j⟩ := Mixed.exists_embedding (K := Qbar) 3
  obtain ⟨f, hf⟩ : ∃ f : PowerSeries Qbar, Eqn f := by
    have h := (II177.unique II178.coupled () () (II178.node Qbar) (le_refl 2) rfl rfl rfl).exists
    rwa [II178.short, II178.long] at h
  have hd : Disc f := by
    refine disc_of_data II178.coupled (le_refl 2) () () (II178.node Qbar) rfl rfl rfl ?_
    rw [II178.short, II178.long]
    exact hf
  have eqF := eqOn_fn hf hd hF hF0 (fun z hz => by
    rw [heF z hz]
    simp [map_ofNat]
    ring)
  have val (β : Qbar) (hβ : ‖algebraMap Qbar ℂ β‖ < 1) (n : ℕ) (hn : n ≠ 0) :
      V f (β ^ n) = F (algebraMap Qbar ℂ β ^ n) := by
    have h : ‖algebraMap Qbar ℂ β ^ n‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hβ hn
    rw [eqF (by simpa using h), V, value_eq_fn, pow_one, map_pow]
    rfl
  have rows (β : Qbar) (hβ : ‖algebraMap Qbar ℂ β‖ < 1) :
      Set.range ![V f β, V f (β ^ 4), V f (β ^ 36)] =
        {F (algebraMap Qbar ℂ β), F (algebraMap Qbar ℂ β ^ 4), F (algebraMap Qbar ℂ β ^ 36)} := by
    have h1 := val β hβ 1 one_ne_zero
    rw [pow_one, pow_one] at h1
    rw [h1, val β hβ 4 (by decide), val β hβ 36 (by decide)]
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union]
  have const (β : Qbar) (hβ : ‖algebraMap Qbar ℂ β‖ < 1) :
      Set.range (fun i : Fin 2 => Mixed.ev (W 2 (twinEq (![⟨1, rfl⟩, ⟨4, rfl⟩] i)).symbol :
        ArithmeticFunction Qbar) (algebraMap Qbar ℂ β)) =
        {W₁ (algebraMap Qbar ℂ β), W₄ (algebraMap Qbar ℂ β)} := by
    have h1 := twin_value (K := Qbar) ⟨1, rfl⟩ hW₁ hW₁0 (fun z hz => by simpa using heW₁ z hz) hβ
    have h4 := twin_value (K := Qbar) ⟨4, rfl⟩ hW₄ hW₄0 (fun z hz => by simpa using heW₄ z hz) hβ
    rw [h1, h4]
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  have e2 : algebraMap Qbar ℂ (2 / 3) = 2 / 3 := by simp [map_ofNat]
  have e1 : algebraMap Qbar ℂ (-1 / 2) = -1 / 2 := by simp [map_ofNat]
  have two : ‖algebraMap Qbar ℂ (2 / 3)‖ < 1 := by
    rw [e2]
    norm_num
  have half : ‖algebraMap Qbar ℂ (-1 / 2)‖ < 1 := by
    rw [e1]
    norm_num
  have num := II178.numbers204 (C := AlgebraicClosure (ZMod 3)) j f hf
  have more := worked_adjoin_numbers f hf
  have r2 := rows _ two
  have r1 := rows _ half
  have c2 := const _ two
  have c1 := const _ half
  rw [e2] at r2
  rw [e1] at r1
  intro d list
  refine ⟨⟨(congrArg d r2.symm).trans num.1, (congrArg d r1.symm).trans num.2⟩,
    (congrArg d ?_).trans more.1, (congrArg d ?_).trans more.2⟩
  · rw [Set.Sum.elim_range, r2]
    exact congrArg (· ∪ _) (c2.trans (by rw [e2])).symm
  · rw [Set.Sum.elim_range, r1]
    exact congrArg (· ∪ _) (c1.trans (by rw [e1])).symm

end WorkedPrinted

end CandidateII.Bridge
