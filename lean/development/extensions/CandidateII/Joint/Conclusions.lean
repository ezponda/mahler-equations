import Core.Finish181
import Core.Return181
import Core.Support

/-!
# From independence at the shifted points to the two conclusions of the Main Theorem

Article II, end of the proof of the Main Theorem. The variants of the theorem (Corollary 5.13 and the paragraph
"A fixed second parameter" of Section 4.5) change the hypotheses, and the second observes only some of the
derivatives. This file separates the last step from the hypotheses.

* `Closed t N α Ob`: the set `Ob` of coordinates is closed under the reduced equations: a row of a coordinate
  in `Ob` involves only coordinates in `Ob`.
* `ConclusionsOn`: both conclusions for the coordinates in `Ob`.
* `conclusionsOn_of_independence`: independence of the values in `Ob` at the points that satisfy (1.3) implies
  both conclusions. It uses that the long weights and the first parameters are nonzero, and none of (R1)-(R3).

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint
open II105 II106 Filter Finset
open scoped Classical Matrix

variable {K : Type} [Field K] [CharZero K] {l q : ℕ}
    {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))

/-- The rows of the equations of the coordinates in `Ob` involve only coordinates in `Ob`. -/
def Closed (α : K) (Ob : Index q G N → Prop) : Prop :=
  ∀ h z, Ob z → ∀ a, (row t N α h z).2 a ≠ 0 → Ob a

variable {t N}

theorem Closed.advance {α : K} {Ob : Index q G N → Prop} (H : Closed t N α Ob) {z : Index q G N} (hz : Ob z)
    (h k : ℕ) : ∀ a, (II105.advance (row t N α) h z k).2 a ≠ 0 → Ob a := by
  induction k with
  | zero =>
    intro a ha
    simp only [II105.advance, coordinate, Finsupp.single_apply] at ha
    obtain rfl : z = a := by
      by_contra hne
      exact ha (ite_eq_right hne)
    exact hz
  | succ k ih =>
    intro a ha
    by_contra hOb
    apply ha
    simp only [II105.advance, substitute, Prod.snd_add, zero_add]
    apply II107.sumAt
    intro w hw
    have hw' := ih w (Finsupp.mem_support_iff.mp hw)
    have h0 : (row t N α (h + k) w).2 a = 0 := by
      by_contra hne
      exact hOb (H _ _ hw' a hne)
    simp [Finsupp.smul_apply, h0]

theorem closed_true (α : K) : Closed t N α (fun _ => True) := fun _ _ _ _ _ => trivial

variable (t N) (Ω : Type) [NormedField Ω] [Algebra K Ω]

/-- The two conclusions of the Main Theorem for the values in `Ω` of the coordinates in `Ob`; for `Ob` everything it
is the conclusion of `II181.Main`. The columns of the matrix also lie in `Ob`. -/
def ConclusionsOn (Ob : Index q G N → Prop) (α : K) (F : ∀ b : Block N, G b.1 → Germ K) : Prop :=
  let V := II181.valAt (q := q) N Ω α F
  ((∀ b, pivot t N α 0 b) → AlgebraicIndependent K (fun u : {z // Ob z} => V 0 u.val)) ∧
  ∀ m : ℕ, ∀ z : Fin m → Index q G N, (∀ i, Ob (z i)) → ∀ level : Fin m → ℕ,
    let ok := fun H => ∀ i, level i ≤ H ∧ pivot t N α H (z i).val.1
    let u := fun i => V (level i) (z i)
    (∃ H, ok H) ∧ ∀ H, ok H →
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        (∀ a, Ob (e a)) ∧ (∀ a, ∃ i, (e a).val.1 = (z i).val.1) ∧
        (∀ i, let R := II105.advance (row t N α) (level i) (z i) (H-level i)
              b i = R.1 ∧ (∀ a, M i a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        II105.AffineFormula M b u (V H ∘ e) ∧ II105.RankFormula M b u

/-- The two conclusions of the Main Theorem for the values in `Ω`; see `II181.Main` and
`CandidateII.Principal.remark_4_5_finite`, where they are written out. -/
def Conclusions (α : K) (F : ∀ b : Block N, G b.1 → Germ K) : Prop :=
  let V := II181.valAt (q := q) N Ω α F
  ((∀ b, pivot t N α 0 b) → AlgebraicIndependent K (V 0)) ∧
  ∀ m : ℕ, ∀ z : Fin m → Index q G N, ∀ level : Fin m → ℕ,
    let ok := fun H => ∀ i, level i ≤ H ∧ pivot t N α H (z i).val.1
    let u := fun i => V (level i) (z i)
    (∃ H, ok H) ∧ ∀ H, ok H →
      ∃ (d : ℕ) (e : Fin d ↪ Index q G N) (b : Fin m → K) (M : Matrix (Fin m) (Fin d) K),
        (∀ a, ∃ i, (e a).val.1 = (z i).val.1) ∧
        (∀ i, let R := II105.advance (row t N α) (level i) (z i) (H-level i)
              b i = R.1 ∧ (∀ a, M i a = R.2 (e a)) ∧ ↑R.2.support ⊆ Set.range e) ∧
        II105.AffineFormula M b u (V H ∘ e) ∧ II105.RankFormula M b u

theorem conclusions_of_on {α : K} {F : ∀ b : Block N, G b.1 → Germ K}
    (h : ConclusionsOn t N Ω (fun _ => True) α F) : Conclusions t N Ω α F := by
  constructor
  · intro hp
    exact (h.1 hp).comp (fun z => ⟨z, trivial⟩) (fun _ _ e => congrArg Subtype.val e)
  · intro m z level
    obtain ⟨h1, h2⟩ := h.2 m z (fun _ => trivial) level
    refine ⟨h1, fun H hH => ?_⟩
    obtain ⟨d, e, b, M, -, h3⟩ := h2 H hH
    exact ⟨d, e, b, M, h3⟩

variable [hp : Fact l.Prime]

/-- The coordinates in `Ob` whose blocks satisfy (1.3) at `H`. -/
abbrev Active (t : Data l q I G) (N : I → Set (K × K)) (Ob : Index q G N → Prop) (α : K) (H : ℕ) : Type :=
  {z : Index q G N // Ob z ∧ pivot t N α H z.val.1}

/-- The last part of the proof of the Main Theorem: from independence at the points that satisfy (1.3) to both
conclusions. The proof is that of `II181.finish`, without the tests and for a closed set of coordinates. -/
theorem conclusionsOn_of_independence [CompleteSpace Ω] {Ob : Index q G N → Prop} {α : K}
    {F : ∀ b : Block N, G b.1 → Germ K} (closed : Closed t N α Ob)
    (hq : 2 ≤ q) (hl : Nat.Coprime q l) (hB : ∀ i, t.B i ≠ 0) (hv : ∀ i, ∀ x ∈ N i, x.1 ≠ 0)
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (indep : ∀ H : ℕ, AlgebraicIndependent K (fun u : Active t N Ob α H =>
      II181.valAt (q := q) N Ω α F H u.val)) :
    ConclusionsOn t N Ω Ob α F := by
  let V := II181.valAt (q := q) N Ω α F
  constructor
  · intro hp
    let f : {z // Ob z} → Active t N Ob α 0 := fun u => ⟨u.val, u.property, hp _⟩
    have hf : Function.Injective f := fun u u' h =>
      Subtype.ext (congrArg (fun v : Active t N Ob α 0 => v.val) h)
    exact (indep 0).comp f hf
  intro m z hOb level
  constructor
  · have ev (i : Fin m) : ∀ᶠ H : ℕ in atTop, level i ≤ H ∧ pivot t N α H (z i).val.1 :=
      let b := (z i).val.1
      (eventually_ge_atTop _).and
        (II181.eventual t b.1 b.2.val hq (hB _) (hv _ _ b.2.property) α ha hz)
    exact (eventually_all.mpr ev).exists
  intro H hh
  let rows := fun i : Fin m => II105.advance (row t N α) (level i) (z i) (H-level i)
  let cols := univ.biUnion (fun i : Fin m => (rows i).2.support)
  let en : Fin cols.card ≃ ↥cols := (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
  let em : Fin cols.card ↪ Index q G N := en.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have blocks (a) : ∃ i, (em a).val.1 = (z i).val.1 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (en a).property
    exact ⟨i, Classical.byContradiction fun he =>
      Finsupp.mem_support_iff.mp hi (II107.advanceOff t α _ _ _ (em a) he)⟩
  have inside (a) : Ob (em a) := by
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (en a).property
    exact closed.advance (hOb i) _ _ _ (Finsupp.mem_support_iff.mp hi)
  let u := fun i => V (level i) (z i)
  let b := fun i => (rows i).1
  let M : Matrix (Fin m) (Fin cols.card) K := fun i a => (rows i).2 (em a)
  have aff : AffineFormula M b u (V H ∘ em) := by
    intro i
    have e := advanceValue (row t N α) V (II181.rowIdentity t N α F sol hq hl hz)
      (level i) (z i) (H-level i)
    rw [Nat.add_sub_of_le (hh i).1] at e
    change V (level i) (z i) = _
    rw [← e]
    change rowValue (rows i) (V H) = _ + ∑ a, _
    unfold rowValue Finsupp.sum
    congr 1
    let f (a : Index q G N) := algebraMap K Ω ((rows i).2 a) * V H a
    change (∑ a ∈ (rows i).2.support, f a) = ∑ a, f ((en a).val)
    calc
      _ = ∑ a ∈ cols, f a := by
        apply Finset.sum_subset (subset_biUnion_of_mem (fun j => (rows j).2.support) (mem_univ i))
        intro a _ ha
        dsimp [f]
        rw [Finsupp.notMem_support_iff.mp ha, map_zero, zero_mul]
      _ = ∑ a : ↥cols, f a.val := (Finset.sum_coe_sort cols f).symm
      _ = _ := (en.sum_comp (fun a => f a.val)).symm
  refine ⟨cols.card, em, b, M, inside, blocks, ?_, aff, ?_⟩
  · intro i
    refine ⟨rfl, fun _ => rfl, ?_⟩
    intro a ha
    have mem : a ∈ cols := Finset.mem_biUnion.mpr ⟨i, mem_univ _, ha⟩
    exact ⟨en.symm ⟨a, mem⟩, congrArg Subtype.val (en.apply_symm_apply ⟨a, mem⟩)⟩
  · have good (a) : pivot t N α H (em a).val.1 := by
      obtain ⟨i, hi⟩ := blocks a
      rw [hi]
      exact (hh i).2
    let f : Fin cols.card → Active t N Ob α H := fun a => ⟨em a, inside a, good a⟩
    have hf : Function.Injective f := fun a a' h =>
      em.injective (congrArg (fun v : Active t N Ob α H => v.val) h)
    have ai : AlgebraicIndependent K (V H ∘ em) := (indep H).comp f hf
    exact AffineElimination.affine_elimination (K := K) (E := K) M b _ ai aff

/-- The case of all coordinates. -/
theorem conclusions_of_independence [CompleteSpace Ω] {α : K} {F : ∀ b : Block N, G b.1 → Germ K}
    (hq : 2 ≤ q) (hl : Nat.Coprime q l) (hB : ∀ i, t.B i ≠ 0) (hv : ∀ i, ∀ x ∈ N i, x.1 ≠ 0)
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (indep : ∀ H : ℕ, AlgebraicIndependent K
      (fun u : II107.Good t N α H => II181.valAt (q := q) N Ω α F H u.val)) :
    Conclusions t N Ω α F := by
  apply conclusions_of_on t N Ω
  apply conclusionsOn_of_independence t N Ω (closed_true α) hq hl hB hv ha hz sol
  intro H
  let f : Active t N (fun _ => True) α H → II107.Good t N α H := fun u => ⟨u.val, u.property.2⟩
  have hf : Function.Injective f := fun u u' h =>
    Subtype.ext (congrArg (fun v : II107.Good t N α H => v.val) h)
  exact (indep H).comp f hf

end CandidateII.Joint
