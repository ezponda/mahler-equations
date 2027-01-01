import Core.Pivot
import Core.Bridge
noncomputable section
namespace II107
open II105 II106 Filter Finset
open scoped Classical
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G)
    (N : I → Set (K × K))
abbrev Good (α : K) (H : ℕ) := {u : Index q G N // pivot t N α H u.val.1}
def Build (α : K) (F : ∀ b : Block N, G b.1 → Germ K) :=
  ∀ H : ℕ, let V := fun k (u : Good t N α H) => valAt N α F k u.val
           ∀ s : Finset (Good t N α H), ∃ T : Tower K (Good t N α H),
             T.Step V H ∧ Set.range (T.index 0) = ↑s ∧
             ∀ P : MvPolynomial (Fin (T.size 0)) K, P ≠ 0 → certified T V H q P
set_option maxHeartbeats 1500000 in
theorem finish (C L : Type) [Field C] [CharP C l] [IsAlgClosed C] [Algebra (ZMod l) C]
    [Algebra.IsAlgebraic (ZMod l) C] [NormedField L] [NormedAlgebra ℚ_[l] L]
    [IsAlgClosure ℚ_[l] L] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [∀ i, Nonempty (G i)] (j : K →+* L) (α : K)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (a : E) σ s Z,
      ArithmeticCriterion q a σ s Z)
    (build : 2 ≤ q → Nat.Coprime q l → tests C t →
      0 < ‖algebraMap K ℂ α‖ → ‖algebraMap K ℂ α‖ < 1 →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) → Build t N α F) :
    Main t N C L j α := by
  intro hq hl test ha hz perm F sol
  let V := valAt (q := q) N α F
  have indep (H : ℕ) : AlgebraicIndependent K (fun u : Good t N α H => V H u.val) :=
    bridge (fun k (u : Good t N α H) => V k u.val) H q hq criterion
      (build hq hl test ha hz perm F sol H)
  constructor
  · intro hp
    exact (indep 0).comp (fun u => ⟨u,hp _⟩) (fun _ _ h => congrArg Subtype.val h)
  intro m z level
  constructor
  · have ev (i : Fin m) : ∀ᶠ H : ℕ in atTop, level i ≤ H ∧ pivot t N α H (z i).val.1 := by
      let b := (z i).val.1
      have hb : t.B b.1 ≠ 0 := by
        intro he
        have h := test.1 b.1
        simp [he,red] at h
      have hx : b.2.val.1 ≠ 0 := by
        intro he
        have h := (perm _ _ b.2.property).1
        rw [he,map_zero,norm_zero] at h
        exact zero_ne_one h
      exact (eventually_ge_atTop _).and (eventual t b.1 b.2.val hq hb hx α ha hz)
    exact (eventually_all.mpr ev).exists
  intro H hh
  let rows := fun i : Fin m => advance (row t N α) (level i) (z i) (H-level i)
  let cols := univ.biUnion (fun i : Fin m => (rows i).2.support)
  let en : Fin cols.card ≃ ↥cols := (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
  let em : Fin cols.card ↪ Index q G N := en.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have blocks (a) : ∃ i, (em a).val.1 = (z i).val.1 := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (en a).property
    exact ⟨i,Classical.byContradiction fun he => Finsupp.mem_support_iff.mp hi (advanceOff t α _ _ _ (em a) he)⟩
  let u := fun i => V (level i) (z i)
  let b := fun i => (rows i).1
  let M : Matrix (Fin m) (Fin cols.card) K := fun i a => (rows i).2 (em a)
  have aff : AffineFormula M b u (V H ∘ em) := by
    intro i
    have e := advanceValue (row t N α) V (rowIdentity t N α F sol hq hl hz)
      (level i) (z i) (H-level i)
    rw [Nat.add_sub_of_le (hh i).1] at e
    change V (level i) (z i) = _
    rw [← e]
    change rowValue (rows i) (V H) = _ + ∑ a, _
    unfold rowValue Finsupp.sum
    congr 1
    let f (a : Index q G N) := algebraMap K ℂ ((rows i).2 a) * V H a
    change (∑ a ∈ (rows i).2.support, f a) = ∑ a, f ((en a).val)
    calc
      _ = ∑ a ∈ cols, f a := by
        apply Finset.sum_subset (subset_biUnion_of_mem (fun j => (rows j).2.support) (mem_univ i))
        intro a _ ha
        dsimp [f]
        rw [Finsupp.notMem_support_iff.mp ha,map_zero,zero_mul]
      _ = ∑ a : ↥cols, f a.val := (Finset.sum_coe_sort cols f).symm
      _ = _ := (en.sum_comp (fun a => f a.val)).symm
  refine ⟨cols.card,em,b,M,blocks,?_,aff,?_⟩
  · intro i
    refine ⟨rfl,fun _ => rfl,?_⟩
    intro a ha
    have mem : a ∈ cols := Finset.mem_biUnion.mpr ⟨i,mem_univ _,ha⟩
    exact ⟨en.symm ⟨a,mem⟩,congrArg Subtype.val (en.apply_symm_apply ⟨a,mem⟩)⟩
  · have good (a) : pivot t N α H (em a).val.1 := by
      obtain ⟨i,hi⟩ := blocks a
      rw [hi]; exact (hh i).2
    have ai : AlgebraicIndependent K (V H ∘ em) :=
      (indep H).comp (fun a => ⟨em a,good a⟩) (fun _ _ he => em.injective (congrArg (fun u : Good t N α H => u.val) he))
    exact AffineElimination.affine_elimination (K:=K) (E:=K) M b _ ai aff
