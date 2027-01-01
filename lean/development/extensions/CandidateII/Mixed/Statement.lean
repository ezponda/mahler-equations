import Core.Defs181
import CandidateII.Mixed.Transport
import CandidateII.Mixed.Blocks

/-!
# Theorem `mixed:weights` (Article II, Theorem 5.6): statement and reduction

`Theorem56 t N Ω C L j α` is the printed statement at the place given by the
normed field `Ω` (values in `Ω` through `algebraMap K Ω`), in the setting of the
place-generic formal Main Theorem `II181.Main` (same data `t`, nodes `N`,
embedding `j`, point `α`, hypotheses and solutions `F`), for any finite list
`E : Fin r → ConstEq l q` of constant equations.

* (i) For any finite list `u` of values `W_i(α^n)`, `n ≥ 1`, and any list `u'`
  `= (V_{level k}(z_k))_k` from the rank assertion of the Main Theorem, the ideal
  of `(u, u')` in `K[Y, Y']` is `I(u) S + I(u') S` and the transcendence degrees add.
* (ii) For distinct symbols the values `W_i(α^n)`, `n ≥ 1`, `q ∤ n`, are
  algebraically independent over `K`; under the pivot condition (`main:pivot`)
  at level `0` for every block they remain independent together with all
  observations of the independence assertion of the Main Theorem.

`theorem56_of_joint` proves `Theorem56` from the formal Main Theorem at the same
place (`II181.Main`, used for the variable side of (i); it is proved in
`II204.main204` for `Ω = ℂ` and in `II204.finite204` for complete ultrametric
`Ω` over `ℚ_[p]`) and the proposition
`JointTowerIndependenceHypothesis`, which `CandidateII.Mixed.joint_of_transport`
derives from Lemma `mixed:transport` (`TransportHypothesis`). Both propositions are
proved in `CandidateII.Mixed.Main56`, which states the theorem without hypotheses
of this kind.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open MvPolynomial II106

variable {l q : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K]
variable {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))

/-- Index coordinates of the variable blocks whose block satisfies the pivot
condition at level `H`. -/
abbrev GoodAt (α : K) (H : ℕ) := {u : Index q G N // pivot t N α H u.val.1}

omit [Fact l.Prime] in
/-- The pivot condition persists to higher levels. -/
theorem pivot_mono {α : K} {H H' : ℕ} {b : Block N} (hp : pivot t N α H b) (hle : H ≤ H') :
    pivot t N α H' b := by
  intro i
  obtain ⟨d, hv, hn⟩ := hp (i + (H' - H))
  refine ⟨d, hv, fun n h1 h2 => ?_⟩
  have h := hn n h1 h2
  rwa [show H + (i + (H' - H)) = H' + i by omega] at h

variable (Ω : Type) [NormedField Ω] [Algebra K Ω]

/-- The value `W_i(α^n)` of the constant equation `E i`. -/
def wValue {r : ℕ} (E : Fin r → ConstEq l q) (α : K) (i : Fin r) (n : ℕ) : Ω :=
  ev (W q (E i).symbol : ArithmeticFunction K) (algebraMap K Ω α ^ n)

/-- **Intermediate conditional form** (level `H`, pivot-restricted) of Lemma
`mixed:transport`. Under the hypotheses of the Main Theorem at the place `Ω`,
for every finite list `S_0, …, S_{r-1}` of weight operators of constant equations
(repetitions allowed) and every level `H`, the values `W_{[j+1]}(α^{q^H n})`
(`= U_j`),
`j < r`, `n ≥ 1`, `q ∤ n`, of the resolvent tower, together with the
observations `V_H(z)` of all index coordinates `z` whose block satisfies the
pivot condition at level `H`, are algebraically independent over `K`.
It is Lemma `mixed:transport` at the point `α^{q^H}` for the nodes whose block
satisfies the pivot condition at level `H`, as used in the printed proof of (i);
`joint_of_transport` derives it from `TransportHypothesis`. -/
def JointTowerIndependenceHypothesis (C L : Type) [Field C] [NormedField L]
    (j : K →+* L) (α : K) : Prop :=
  2 ≤ q → Nat.Coprime q l → tests C t →
  0 < ‖algebraMap K Ω α‖ → ‖algebraMap K Ω α‖ < 1 →
  (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
  ∀ F : ∀ b : Block N, G b.1 → Germ K,
  (∀ b g, solves t b.1 b.2.val g (F b g)) →
  ∀ (r : ℕ) (E : Fin r → ConstEq l q) (H : ℕ),
    AlgebraicIndependent K (Sum.elim (chainValue Ω q (chainSymbols E) α H : ChainIndex q r → Ω)
      (fun u : GoodAt t N α H => II181.valAt (q := q) N Ω α F H u.val))

/-- **Theorem `mixed:weights`** (Article II, Theorem 5.6), items (i) and (ii). -/
def Theorem56 (C L : Type) [Field C] [NormedField L] (j : K →+* L) (α : K) : Prop :=
  2 ≤ q → Nat.Coprime q l → tests C t →
  0 < ‖algebraMap K Ω α‖ → ‖algebraMap K Ω α‖ < 1 →
  (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
  ∀ F : ∀ b : Block N, G b.1 → Germ K,
  (∀ b g, solves t b.1 b.2.val g (F b g)) →
  ∀ (r : ℕ) (E : Fin r → ConstEq l q),
  (∀ (m : ℕ) (c : Fin m → Fin r × ℕ), (∀ k, 0 < (c k).2) →
    ∀ (m' : ℕ) (z : Fin m' → Index q G N) (level : Fin m' → ℕ),
      RingHom.ker (aeval (R := K) (Sum.elim (fun k => wValue Ω E α (c k).1 (c k).2)
          (fun i => II181.valAt (q := q) N Ω α F (level i) (z i)))) =
        Ideal.map (rename (R := K) Sum.inl)
          (RingHom.ker (aeval (R := K) (fun k => wValue Ω E α (c k).1 (c k).2))) ⊔
        Ideal.map (rename (R := K) Sum.inr)
          (RingHom.ker (aeval (R := K) (fun i => II181.valAt (q := q) N Ω α F (level i) (z i)))) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim
          (fun k => wValue Ω E α (c k).1 (c k).2)
          (fun i => II181.valAt (q := q) N Ω α F (level i) (z i))))) =
        Algebra.trdeg K (IntermediateField.adjoin K
          (Set.range (fun k => wValue Ω E α (c k).1 (c k).2))) +
        Algebra.trdeg K (IntermediateField.adjoin K
          (Set.range (fun i => II181.valAt (q := q) N Ω α F (level i) (z i))))) ∧
  (Function.Injective (fun i => (E i).symbol) →
    AlgebraicIndependent K (fun x : Fin r × Label q => wValue Ω E α x.1 x.2.val) ∧
    ((∀ b, pivot t N α 0 b) →
      AlgebraicIndependent K (Sum.elim (fun x : Fin r × Label q => wValue Ω E α x.1 x.2.val)
        (II181.valAt (q := q) N Ω α F 0))))

variable {L : Type} [NormedField L] [NormedAlgebra ℚ_[l] L] {C : Type} [Field C]
  [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
  [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]

/-- Theorem `mixed:weights` from the stable Main Theorem and the single
proposition `JointTowerIndependenceHypothesis`. -/
theorem theorem56_of_joint [CompleteSpace Ω] (j : K →+* L) (α : K)
    (hMain : II181.Main t N Ω C L j α)
    (hJ : JointTowerIndependenceHypothesis t N Ω C L j α) : Theorem56 t N Ω C L j α := by
  intro hq hql htests hα0 hα1 hnodes F hF r E
  have hl : 0 < l := (Fact.out : l.Prime).pos
  have hT : ∀ j, ∀ d ∈ (chainSymbols E j).support, 0 < d ∧ Nat.Coprime d q :=
    fun j _ hd => support_chainSymbols hl hql E j hd
  have hW : ∀ i : Fin r, wValue Ω E α i = fun n =>
      ev (W q (chainSymbols E i.val) : ArithmeticFunction K) (algebraMap K Ω α ^ n) := by
    intro i
    funext n
    rw [wValue, chainSymbols_of_lt]
  have main := hMain hq hql htests hα0 hα1 hnodes F hF
  dsimp only at main
  refine ⟨?_, ?_⟩
  · intro m c hc m' z level
    obtain ⟨⟨H₁, hH₁⟩, hrank⟩ := main.2 m' z level
    obtain ⟨H₀, hchain⟩ := chain_affine hq (chainSymbols E) hT hα1 c hc
    have hok : ∀ i, level i ≤ max H₀ H₁ ∧ pivot t N α (max H₀ H₁) (z i).val.1 := fun i =>
      ⟨(hH₁ i).1.trans (le_max_right _ _), pivot_mono t N (hH₁ i).2 (le_max_right _ _)⟩
    obtain ⟨d', e', b', M', hcov, -, hform', -⟩ := hrank (max H₀ H₁) hok
    obtain ⟨d, e, b, M, hform⟩ := hchain (max H₀ H₁) (le_max_left _ _)
    let e'' : Fin d' → GoodAt t N α (max H₀ H₁) := fun a =>
      ⟨e' a, by
        obtain ⟨i, hi⟩ := hcov a
        rw [hi]
        exact (hok i).2⟩
    have hinj : Function.Injective (Sum.map e e'') :=
      Sum.map_injective.mpr ⟨e.injective, fun a a' h => e'.injective (congrArg Subtype.val h)⟩
    have hξ := (hJ hq hql htests hα0 hα1 hnodes F hF r E (max H₀ H₁)).comp _ hinj
    rw [Sum.elim_comp_map] at hξ
    exact joint_formulas _ _ b M _ b' M' _
      (fun k => (congrFun (hW (c k).1) (c k).2).trans (hform k)) hform' hξ
  · intro hinj
    have hsym : ∀ i < r, ∀ h < i, chainSymbols E i ≠ chainSymbols E h := by
      intro i hi h hh he
      have e1 := chainSymbols_of_lt E ⟨i, hi⟩
      have e2 := chainSymbols_of_lt E ⟨h, by omega⟩
      dsimp only at e1 e2
      rw [e1, e2] at he
      have := congrArg Fin.val (hinj he)
      dsimp only at this
      omega
    have e3 : (fun x : Fin r × Label q => wValue Ω E α x.1 x.2.val) = fun x =>
        ev (W q (chainSymbols E x.1.val) : ArithmeticFunction K) (algebraMap K Ω α ^ x.2.val) := by
      funext x
      exact congrFun (hW x.1) x.2.val
    rw [e3]
    refine ⟨?_, fun hpiv => ?_⟩
    · have h0 := hJ hq hql htests hα0 hα1 hnodes F hF r E 0
      exact (independent_W hq (chainSymbols E) hT hsym hα1 _ h0).comp Sum.inl Sum.inl_injective
    · let toGood : Index q G N → GoodAt t N α 0 := fun u => ⟨u, hpiv u.val.1⟩
      have hinj' : Function.Injective (Sum.map (id : ChainIndex q r → ChainIndex q r) toGood) :=
        Sum.map_injective.mpr ⟨Function.injective_id, fun a a' h => congrArg Subtype.val h⟩
      have h0 := (hJ hq hql htests hα0 hα1 hnodes F hF r E 0).comp _ hinj'
      rw [Sum.elim_comp_map] at h0
      exact independent_W hq (chainSymbols E) hT hsym hα1 (II181.valAt (q := q) N Ω α F 0) h0

end CandidateII.Mixed
