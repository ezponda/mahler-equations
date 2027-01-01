import CandidateII.Mixed.Statement

/-!
# Lemma `mixed:transport` (Article II, Lemma 5.12): statement and use

`TransportHypothesis t Ω C L j` is the joint assertion of the printed Lemma
`mixed:transport`, for every point `α` and every node set `N` satisfying the
hypotheses of the Main Theorem: under the pivot condition (`main:pivot`) for
every block, the values `W_{[j]}(α^n)` (`j ≤ r`, `n ≥ 1`, `q ∤ n`) of the divided
differences of any weight operators `S_1, …, S_r`, together with all observations
of the independence assertion of the Main Theorem, are algebraically
independent over `K`. (The divided differences `W_{[j]}` of the paper are the
series `U q S (j-1)` of `CandidateII.Mixed.Tower`.)

`joint_of_transport` derives the level-`H`, pivot-restricted form
`JointTowerIndependenceHypothesis` used in the reduction, by passing to the
point `α^{q^H}` and to the sub-family of nodes whose block satisfies the pivot
condition at level `H`. `theorem56_of_transport` gives Theorem `mixed:weights`
from `II204.main204` and this proposition, and
`transport_constants` gives the first assertion of Lemma `mixed:transport`
(no variable blocks) from it.

This file does not prove the proposition. It is proved in `CandidateII.Mixed.Main56`
(`transport_complex`, `transport_finite`); the name `...Hypothesis` is historical.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II106

variable {l q : ℕ} [Fact l.Prime] {K : Type} [Field K] [CharZero K]
variable {I : Type} {G : I → Type} (t : Data l q I G)
variable (Ω : Type) [NormedField Ω] [Algebra K Ω]

/-- **Statement of Lemma `mixed:transport` (Article II, Lemma 5.12), joint
assertion.** Proved in `Main56` (`transport_complex`, `transport_finite`). For every node set `N` and every point `α` satisfying the
hypotheses of the Main Theorem, every family of solutions `F`, the pivot
condition at level `0` for every block, and every finite list
`E : Fin r → ConstEq l q` of constant equations (repetitions allowed), the
values `W_{[j]}(α^n)`, `j < r`, `n ≥ 1`, `q ∤ n`, together with all observations
`V_0(z)` of the independence assertion of the Main Theorem, are algebraically
independent over `K`. The proof in the paper uses Lemmas `mixed:reduction`,
`mixed:diffgen`, `mixed:gluing` (joint Witt coordinates and joint genericity),
the multiplicity estimate, Proposition `core:criterion` and Lemma
`core:height`. Its variable part
alone is the stable independence assertion (`II204.main204`). -/
def TransportHypothesis (C L : Type) [Field C] [NormedField L] (j : K →+* L) : Prop :=
  ∀ (N : I → Set (K × K)) (α : K), 2 ≤ q → Nat.Coprime q l → tests C t →
  0 < ‖algebraMap K Ω α‖ → ‖algebraMap K Ω α‖ < 1 →
  (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
  ∀ F : ∀ b : Block N, G b.1 → Germ K,
  (∀ b g, solves t b.1 b.2.val g (F b g)) →
  (∀ b, pivot t N α 0 b) →
  ∀ (r : ℕ) (E : Fin r → ConstEq l q),
    AlgebraicIndependent K (Sum.elim (chainValue Ω q (chainSymbols E) α 0 : ChainIndex q r → Ω)
      (II181.valAt (q := q) N Ω α F 0))

variable (N : I → Set (K × K))

omit [Fact l.Prime] in
/-- The level-`H`, pivot-restricted joint independence follows from the joint
assertion of Lemma `mixed:transport` at the point `α^{q^H}`, applied to the nodes
whose block satisfies the pivot condition at level `H`. -/
theorem joint_of_transport {C L : Type} [Field C] [NormedField L] (j : K →+* L) (α : K)
    (hT : TransportHypothesis t Ω C L j) : JointTowerIndependenceHypothesis t N Ω C L j α := by
  intro hq hql htests hα0 hα1 hnodes F hF r E H
  have hqH : q ^ H ≠ 0 := pow_ne_zero _ (by omega)
  let N' : I → Set (K × K) := fun i => {x | ∃ hx : x ∈ N i, pivot t N α H ⟨i, ⟨x, hx⟩⟩}
  let blk : Block N' → Block N := fun b => ⟨b.1, ⟨b.2.val, b.2.prop.fst⟩⟩
  let F' : ∀ b : Block N', G b.1 → Germ K := fun b g => F (blk b) g
  have h' := hT N' (α ^ q ^ H) hq hql htests
    (by rw [map_pow, norm_pow]; exact pow_pos hα0 _)
    (by rw [map_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hα1 hqH)
    (fun i x hx => hnodes i x hx.fst) F' (fun b g => hF (blk b) g)
    (fun b i => by
      obtain ⟨d, hv, hn⟩ := b.2.prop.snd i
      refine ⟨d, hv, fun n h1 h2 => ?_⟩
      have h3 := hn n h1 h2
      rwa [← pow_mul, ← mul_assoc, ← pow_add, zero_add]) r E
  let back : GoodAt t N α H → Index q G N' := fun u =>
    ⟨⟨⟨u.val.val.1.1, ⟨u.val.val.1.2.val, ⟨u.val.val.1.2.prop, u.prop⟩⟩⟩, u.val.val.2⟩,
      u.val.prop⟩
  have hback : Function.Injective (Sum.map (id : ChainIndex q r → ChainIndex q r) back) := by
    refine Sum.map_injective.mpr ⟨Function.injective_id, fun u u' h => ?_⟩
    apply Subtype.ext
    exact congrArg (fun z : Index q G N' => (⟨⟨blk z.val.1, z.val.2⟩, z.prop⟩ : Index q G N)) h
  have h2 := h'.comp _ hback
  rw [Sum.elim_comp_map] at h2
  have e1 : (chainValue Ω q (chainSymbols E) (α ^ q ^ H) 0 : ChainIndex q r → Ω) ∘ id =
      chainValue Ω q (chainSymbols E) α H := by
    funext x
    simp only [Function.comp_apply, id, chainValue, map_pow, ← pow_mul, pow_zero, one_mul]
  have e2 : II181.valAt (q := q) N' Ω (α ^ q ^ H) F' 0 ∘ back =
      fun u : GoodAt t N α H => II181.valAt (q := q) N Ω α F H u.val := by
    funext u
    obtain ⟨⟨⟨b, g, n, jj, r', s⟩, hz⟩, hp⟩ := u
    simp only [Function.comp_apply, II181.valAt, map_pow, ← pow_mul, pow_zero, one_mul, mul_assoc]
    rfl
  rw [e1, e2] at h2
  exact h2

omit [Fact l.Prime] in
/-- The first assertion of Lemma `mixed:transport` (no variable blocks) follows
from the joint assertion with the empty node set. -/
theorem transport_constants {C L : Type} [Field C] [NormedField L] (j : K →+* L)
    (hT : TransportHypothesis t Ω C L j) (α : K) (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (htests : tests C t) (hα0 : 0 < ‖algebraMap K Ω α‖) (hα1 : ‖algebraMap K Ω α‖ < 1)
    (r : ℕ) (E : Fin r → ConstEq l q) :
    AlgebraicIndependent K (chainValue Ω q (chainSymbols E) α 0 : ChainIndex q r → Ω) :=
  (hT (fun _ => ∅) α hq hql htests hα0 hα1 (fun _ x hx => absurd hx (Set.notMem_empty x))
    (fun b => absurd b.2.prop (Set.notMem_empty _))
    (fun b => absurd b.2.prop (Set.notMem_empty _))
    (fun b => absurd b.2.prop (Set.notMem_empty _)) r E).comp Sum.inl Sum.inl_injective

variable {L : Type} [NormedField L] [NormedAlgebra ℚ_[l] L] {C : Type} [Field C]
  [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C] [Algebra.IsAlgebraic (ZMod l) C]
  [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]

/-- **Theorem `mixed:weights`** (Article II, Theorem 5.6), items (i) and (ii), from
the stable Main Theorem and the proposition
`TransportHypothesis` (the joint assertion of Lemma `mixed:transport`). -/
theorem theorem56_of_transport [CompleteSpace Ω] (j : K →+* L) (α : K)
    (hMain : II181.Main t N Ω C L j α) (hT : TransportHypothesis t Ω C L j) :
    Theorem56 t N Ω C L j α :=
  theorem56_of_joint t N Ω j α hMain (joint_of_transport t Ω N j α hT)

end CandidateII.Mixed
