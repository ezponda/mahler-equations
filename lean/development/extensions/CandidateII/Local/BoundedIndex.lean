import Core.MahlerII.Norm.Index
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Bounded index under projection (Article II, Lemma 3.7, `norm:index`)

Printed statement: let `G` be an irreducible algebraic group over an algebraically closed field and `A_r` an
increasing sequence of finite subgroups of its group of points with Zariski dense union. If `B_r ⊆ A_r` are
increasing subgroups and `[A_r : B_r] ≤ d` for every `r`, then `⋃_r B_r` is Zariski dense in `G`.

`bounded_index_dense` proves it for a group scheme `G` over a field `k` (a group object in the schemes over
`Spec k`) whose underlying space is irreducible. The group of points is the group of sections `Spec k ⟶ G`, a
section has the image `Points.at` in the space of `G`, and density is density of these images in that space.
The stable theorem `MahlerII.Norm.bounded_index_dense` is the statement for abstract groups with an
irreducible topology and continuous left translations.

Difference: stronger. `k` need not be algebraically closed and `G` need not be of finite type.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

universe u
variable {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]

/-- The group `G(k)` of the points of a group scheme over `k`. -/
abbrev Points := 𝟙_ (Over (Spec (.of k))) ⟶ G

/-- The point of the underlying space of `G` given by an element of `G(k)`. -/
def Points.at (p : Points G) : G.left := p.left (IsLocalRing.closedPoint k)

/-- Left translation by an element of `G(k)`, as a morphism of schemes over `k`. -/
def leftTranslation (g : Points G) : G ⟶ G := lift (toUnit G ≫ g) (𝟙 G) ≫ μ

theorem mul_eq_comp (g x : Points G) : g * x = x ≫ leftTranslation G g := by
  simp [Hom.mul_def, leftTranslation, comp_lift_assoc]

theorem at_mul (g x : Points G) : Points.at G (g * x) = (leftTranslation G g).left (Points.at G x) := by
  rw [mul_eq_comp]
  simp only [Points.at, Over.comp_left]
  rfl

/-- **Lemma 3.7** (`norm:index`): bounded index under projection, for group schemes. -/
theorem bounded_index_dense [IrreducibleSpace G.left] (A B : ℕ → Subgroup (Points G))
    (hA : Monotone A) (hB : Monotone B) (hBA : ∀ r, B r ≤ A r) (hfin : ∀ r, Finite (A r))
    (hdense : Dense (⋃ r, Points.at G '' (A r : Set (Points G)))) (d : ℕ)
    (hidx : ∀ r, (B r).relIndex (A r) ≤ d) :
    Dense (⋃ r, Points.at G '' (B r : Set (Points G))) := by
  let : TopologicalSpace (Points G) := TopologicalSpace.induced (Points.at G) inferInstance
  have ind : Topology.IsInducing (Points.at G) := ⟨rfl⟩
  have range : DenseRange (Points.at G) :=
    hdense.mono (Set.iUnion_subset fun _ => Set.image_subset_range _ _)
  have irr : IrreducibleSpace (Points G) := by
    have h : IsPreirreducible (Set.range (Points.at G)) := by
      rw [← isPreirreducible_iff_closure, range.closure_range]
      exact (IrreducibleSpace.isIrreducible_univ G.left).isPreirreducible
    refine { isPreirreducible_univ := ?_, toNonempty := ⟨1⟩ }
    rintro U V hU hV ⟨x, -, hx⟩ ⟨y, -, hy⟩
    obtain ⟨U', oU, rfl⟩ := ind.isOpen_iff.mp hU
    obtain ⟨V', oV, rfl⟩ := ind.isOpen_iff.mp hV
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := h U' V' oU oV ⟨_, ⟨x, rfl⟩, hx⟩ ⟨_, ⟨y, rfl⟩, hy⟩
    exact ⟨z, Set.mem_univ _, hz⟩
  have trans : ∀ g : Points G, Continuous (fun x => g * x) := by
    intro g
    rw [ind.continuous_iff]
    have e : Points.at G ∘ (fun x => g * x) = (leftTranslation G g).left ∘ Points.at G :=
      funext fun x => at_mul G g x
    rw [e]
    exact (leftTranslation G g).left.continuous.comp ind.continuous
  rw [← Set.image_iUnion] at hdense ⊢
  have dA : Dense (⋃ r, (A r : Set (Points G))) := ind.dense_iff.mpr fun x => hdense _
  exact range.dense_image ind.continuous
    (MahlerII.Norm.bounded_index_dense trans A B hA hB hBA hfin dA d hidx)

end CandidateII.Local
