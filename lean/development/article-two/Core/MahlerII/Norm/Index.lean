/-
Lemma 3.7 `norm:index` (norm.tex 447–461): bounded index under projection.

Faithfulness: the paper's `G` is an irreducible algebraic group over an algebraically closed
field with its Zariski topology. Only two properties are used, and they are the hypotheses
here: `G` is an irreducible topological space and every left translation is continuous
(hence a homeomorphism). No continuity of multiplication in both variables is assumed, which
matters because the Zariski topology of `G × G` is not the product topology.
-/
import Mathlib.Topology.Irreducible
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Homeomorph.Defs

namespace MahlerII.Norm

open Set

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Left translation as a homeomorphism, from continuity of all left translations. -/
def leftHomeo (htrans : ∀ g : G, Continuous (fun x => g * x)) (g : G) : G ≃ₜ G where
  toFun x := g * x
  invFun x := g⁻¹ * x
  left_inv x := by simp
  right_inv x := by simp
  continuous_toFun := htrans g
  continuous_invFun := htrans g⁻¹

/-- **Lemma 3.7 (`norm:index`).** Let `G` be irreducible with continuous left translations,
`A_r` an increasing sequence of finite subgroups with dense union, and `B_r ≤ A_r` increasing
subgroups with `[A_r : B_r] ≤ d`. Then `⋃ B_r` is dense. -/
theorem bounded_index_dense [IrreducibleSpace G]
    (htrans : ∀ g : G, Continuous (fun x => g * x))
    (A B : ℕ → Subgroup G) (hA : Monotone A) (hB : Monotone B) (hBA : ∀ r, B r ≤ A r)
    (hfin : ∀ r, Finite (A r)) (hdense : Dense (⋃ r, (A r : Set G)))
    (d : ℕ) (hidx : ∀ r, (B r).relIndex (A r) ≤ d) :
    Dense (⋃ r, (B r : Set G)) := by
  set Binf : Subgroup G := ⨆ r, B r with hBinf
  have hBcoe : (Binf : Set G) = ⋃ r, (B r : Set G) :=
    Subgroup.coe_iSup_of_directed hB.directed_le
  set Ainf : Set G := ⋃ r, (A r : Set G)
  -- the cosets of `Binf` meeting `Ainf` form a finite set
  set S : Set (G ⧸ Binf) := QuotientGroup.mk '' Ainf with hS
  have hSfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (d + 1)
    -- lift every element of `F` to `Ainf`, and find a common stage `r`
    have hlift : ∀ x ∈ F, ∃ a : G, ∃ r, a ∈ A r ∧ (QuotientGroup.mk a : G ⧸ Binf) = x := by
      intro x hx
      obtain ⟨a, ha, rfl⟩ := hFS hx
      obtain ⟨r, hr⟩ := mem_iUnion.1 ha
      exact ⟨a, r, hr, rfl⟩
    choose! lift stage hstage hmk using hlift
    obtain ⟨r, hr⟩ : ∃ r, ∀ x ∈ F, stage x ≤ r :=
      ⟨F.sup stage, fun x hx => Finset.le_sup hx⟩
    have hinA : ∀ x ∈ F, lift x ∈ A r := fun x hx => hA (hr x hx) (hstage x hx)
    -- injective map from `F` into `A r ⧸ (B r).subgroupOf (A r)`
    let φ : F → (A r) ⧸ (B r).subgroupOf (A r) := fun x =>
      QuotientGroup.mk ⟨lift x, hinA x x.2⟩
    have hφ : Function.Injective φ := by
      intro x y hxy
      have h1 := QuotientGroup.eq.1 hxy
      rw [Subgroup.mem_subgroupOf] at h1
      have h2 : (lift x)⁻¹ * lift y ∈ Binf := by
        have : (B r : Subgroup G) ≤ Binf := le_iSup B r
        simpa using this h1
      have : (QuotientGroup.mk (lift x) : G ⧸ Binf) = QuotientGroup.mk (lift y) :=
        QuotientGroup.eq.2 h2
      rw [hmk x x.2, hmk y y.2] at this
      exact Subtype.ext this
    haveI : Finite (A r) := hfin r
    have hcard := Nat.card_le_card_of_injective φ hφ
    have : Nat.card F = d + 1 := by simpa using hFcard
    have hrel : Nat.card ((A r) ⧸ (B r).subgroupOf (A r)) ≤ d := by
      have := hidx r
      rwa [Subgroup.relIndex, Subgroup.index] at this
    omega
  -- `Ainf` is covered by finitely many translates of `Binf`
  have hcover : Ainf ⊆ ⋃ x ∈ S, (fun y => x.out * y) '' (Binf : Set G) := by
    intro a ha
    refine mem_iUnion₂.2 ⟨QuotientGroup.mk a, ⟨a, ha, rfl⟩, ?_⟩
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Binf a
    refine ⟨h⁻¹, by simpa using (Binf.inv_mem h.2), ?_⟩
    simp [hh, mul_assoc]
  -- take closures
  have huniv : (univ : Set G) ⊆ ⋃ x ∈ S, (fun y => x.out * y) '' closure (Binf : Set G) := by
    have h1 : closure Ainf ⊆ closure (⋃ x ∈ S, (fun y => x.out * y) '' (Binf : Set G)) :=
      closure_mono hcover
    rw [hdense.closure_eq, hSfin.closure_biUnion] at h1
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (h1 hz)
    refine mem_iUnion₂.2 ⟨x, hx, ?_⟩
    have := (leftHomeo htrans x.out).image_closure (Binf : Set G)
    simp only [leftHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk] at this
    rwa [this]
  -- irreducibility: one translate of the closure is everything
  obtain ⟨Z, hZ, hsub⟩ := (isIrreducible_iff_sUnion_isClosed.1 (IrreducibleSpace.isIrreducible_univ G))
    (hSfin.toFinset.image fun x => (fun y => x.out * y) '' closure (Binf : Set G))
    (by
      intro z hz
      simp only [Finset.mem_image] at hz
      obtain ⟨x, -, rfl⟩ := hz
      exact (leftHomeo htrans x.out).isClosedMap _ isClosed_closure)
    (by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (huniv hz)
      exact mem_sUnion.2 ⟨_, by simp only [Finset.coe_image, Set.mem_image,
        Set.Finite.coe_toFinset]; exact ⟨x, hx, rfl⟩, hzx⟩)
  simp only [Finset.mem_image] at hZ
  obtain ⟨x, -, rfl⟩ := hZ
  rw [← hBcoe, Dense]
  intro z
  obtain ⟨w, hw, hwz⟩ := hsub (mem_univ (x.out * z))
  simp only [mul_right_inj] at hwz
  exact hwz ▸ hw

end MahlerII.Norm
