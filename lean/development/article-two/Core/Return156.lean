import Core.Clear156
import Core.Price156
noncomputable section
namespace II156
open II105 II106 II107 II108 II150 II151 II153 II154 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

variable {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l] [IsAlgClosed C]
    {T : Tags N G} {d : Pair l j T J}

structure Diagram (g : Grid t j u M J) (s : II155.Setup C q) (B : ℕ) where
  r : LocalRows C g.columns.dim
  degree : ∀ i, (r.d i).natDegree ≤ localCap g B i ∧ (r.p i).totalDegree ≤ localCap g B i
  eq : ∀ i, algebraMap (Polynomial C) _ (r.d i) * reduced C g.columns i =
    germ (fun k => PowerSeries.expand q (by have := s.a.pos; omega) (reduced C g.columns k)) (r.p i)
  fin : (MvPolynomial.aeval (R:=RatFunc C) r.coords).toRingHom.Finite
  scalar : scalarGeneric g.columns s.world
  density : dense (kernels g.columns s.world (r.sys 0))
  translation : kernels g.columns s.world (r.sys 0) ⊆ stabilizer g.columns s.world

def Task (a : Model t d) (s : II155.Setup C q) :=
  ∃ B : ℕ, ∀ (m M : ℕ) (e : Fin m ↪ Window N G q T J),
    0 < m → (∀ i, lab (e i).val ≤ M) →
    ∀ g : Grid t j (fun i => (e i).val) M J, g.par = a.par →
      Nonempty (Diagram g s B)

omit [CharZero K] [Algebra (ZMod l) C] [CharP C l] [IsAlgClosed C] in
theorem kerEq (g : Grid t j u M J) (s : II155.Setup C q)
    (r : LocalRows C g.columns.dim) (L : ℕ) :
    kernels g.columns s.world (r.sys L) = kernels g.columns s.world (r.sys 0) := by
  have eq : phi s.world (r.sys L) = phi s.world (r.sys 0) := by
    funext z
    rw [r.same,r.same]
  unfold kernels II150.step
  rw [eq]

theorem makeGeom (g : Grid t j u M J) (s : II155.Setup C q)
    {B : ℕ} (z : Diagram g s B) (L D : ℕ) (P : CostPoly)
    (h : ∀ i, localCap g B i ≤ L)
    (size : Real.log (((g.columns.dim+1)*L+2 : ℕ) : ℝ) ≤ II150.cost P (lab ∘ u) D M) :
    Nonempty (Geometry g s.world P D) := by
  refine ⟨⟨z.r.sys L, Nat.le_add_left _ _,z.r.finite L _ (by have := s.a.pos; omega)
    (fun i => ⟨(z.degree i).1.trans (h i),(z.degree i).2.trans (h i)⟩) z.eq z.fin,
    fun _ => z.scalar,?_,?_,size⟩⟩
  · rw [kerEq]
    exact fun _ => z.density
  · rw [kerEq]
    exact fun _ => z.translation

theorem ready (a : Model t d) (s : II155.Setup C q) (h : Task a s) : Ready a s.world := by
  obtain ⟨B,h⟩ := h
  obtain ⟨P,hP⟩ := II156.price l B (high t T)
  let b := ∑ x ∈ projected T, Grid.width J a.par x
  let c := (projected T).sup (Grid.branches t) + 1
  refine ⟨boxPoly l b c + 2 + P,?_⟩
  intro m D M e hm _ hM g gp
  let u := fun i => (e i).val
  have pos : 0 < M := lt_of_lt_of_le (u ⟨0,hm⟩).property.1 (hM _)
  have sub : activeBlocks u ⊆ projected T := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨tag (u i),(e i).property.1,rfl⟩
  obtain ⟨z⟩ := h m M e hm hM g gp
  let L := limit l B (high t T) M
  refine makeGeom g s z L D _ (within g T sub B) ?_
  have dim := g.dimension _ sub
  rw [gp] at dim
  have dim' : ((g.columns.dim + 1 : ℕ) : ℝ) ≤ II150.cost (boxPoly l b c) (lab ∘ u) D M :=
    (Nat.cast_le.mpr (Nat.add_le_add_right dim 1)).trans (boxBound l b c (lab ∘ u) pos)
  have hL : 0 < L := by
    have := hp.out.pos
    unfold L limit cap
    positivity
  apply (overhead g.columns.dim L hL).trans
  simp only [II150.cost,map_add,map_ofNat]
  exact add_le_add (add_le_add dim' le_rfl) (hP (D:=D) (lab ∘ u) pos)

open II155
variable [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
theorem main156 (t : Data l q I G) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → ∀ s : Setup C q, Local21 t s.world)
    (need : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ s : Setup C q, Local21 t s.world → ∀ (T : Tags N G) (J : ℕ),
      ∀ d : Pair l j T J, Nonempty (Model t d) → ∃ a : Model t d, Task a s) :
    Main t N C L j α := by
  apply main155 t N j α mult prop21
  intro h c tests nodes s loc T J d model
  obtain ⟨a,ha⟩ := need h c tests nodes s loc T J d model
  exact ⟨a,ready a s ha⟩
