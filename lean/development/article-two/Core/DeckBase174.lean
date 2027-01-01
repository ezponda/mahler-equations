import Core.Return170
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Normal.Basic
noncomputable section
namespace II174.Deck
open IntermediateField Polynomial Module
variable {C Ω : Type} [Field C] [Field Ω] [Algebra C Ω]
theorem pairEq (C : Type) [Field C] {Ω : Type} [Field Ω] [Algebra C Ω]
    (x y : Ω) : IntermediateField.adjoin C {x,y} =
      IntermediateField.restrictScalars C (C⟮x⟯⟮y⟯ : IntermediateField C⟮x⟯ Ω) := by
  rw [restrictScalars_adjoin,adjoin_union]
  have self : IntermediateField.adjoin C (C⟮x⟯ : Set Ω) = C⟮x⟯ :=
    le_antisymm (adjoin_le_iff.mpr (fun _ h => h)) (fun _ h => subset_adjoin C _ h)
  rw [self,show ({x,y} : Set Ω) = {x} ∪ {y} by ext; simp [or_comm],adjoin_union]

theorem pairMem (x y z : Ω) :
    z ∈ IntermediateField.adjoin C {x,y} ↔ z ∈ C⟮x⟯⟮y⟯ := by
  rw [pairEq]
  rfl

theorem degree (x y : Ω) [Algebra.IsAlgebraic C⟮x⟯ Ω] :
    finrank C⟮x⟯ C⟮x⟯⟮y⟯ = (minpoly C⟮x⟯ y).natDegree :=
  IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral y)

theorem maps (φ : Ω ≃ₐ[C] Ω) {S : Set Ω} {L : IntermediateField C Ω}
    (h : ∀ a ∈ S, φ a ∈ L) {z : Ω} (hz : z ∈ IntermediateField.adjoin C S) :
    φ z ∈ L := by
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap a => rw [φ.commutes]; exact L.algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact L.add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact L.mul_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact L.inv_mem hx

theorem fixes (φ : Ω ≃ₐ[C] Ω) {S : Set Ω}
    (h : ∀ a ∈ S, φ a = a) {z : Ω} (hz : z ∈ IntermediateField.adjoin C S) :
    φ z = z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap a => exact φ.commutes a
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,hx,hy]
  | inv x _ hx => rw [map_inv₀,hx]

theorem iterateX (x : Ω) (σ : Ω ≃ₐ[C] Ω) {q : ℕ} (hσ : σ x = x^q)
    (n : ℕ) : (σ^n) x = x^(q^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    change (σ^n) (σ x) = _
    rw [hσ,map_pow,ih,← pow_mul,pow_succ]

theorem iterateY (x y : Ω) (σ : Ω ≃ₐ[C] Ω) {q : ℕ} (hσ : σ x = x^q)
    (hy : y ∈ IntermediateField.adjoin C {x, σ y}) (n : ℕ) :
    y ∈ IntermediateField.adjoin C {x, (σ^n) y} := by
  induction n with
  | zero => apply subset_adjoin; simp
  | succ n ih =>
    let L := IntermediateField.adjoin C {x, (σ^(n+1)) y}
    have hx : x ∈ L := subset_adjoin C _ (by simp)
    have h : (σ^n) y ∈ L := by
      apply maps (σ^n) _ hy
      intro a ha
      rcases Set.mem_insert_iff.mp ha with rfl|e
      · rw [iterateX _ _ hσ]; exact pow_mem hx (q^n)
      rw [Set.mem_singleton_iff.mp e]
      have ee : (σ^n) (σ y) = (σ^(n+1)) y := by rw [pow_succ]; rfl
      rw [ee]
      exact subset_adjoin C _ (by simp)
    exact (adjoin_le_iff.mpr (show ({x,(σ^n) y} : Set Ω) ⊆ L by
      simp only [Set.insert_subset_iff,Set.singleton_subset_iff]; exact ⟨hx,h⟩)) ih
theorem stable {K : Type} [Field K] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (φ : Ω ≃+* Ω) (α : K →+* K)
    (comm : ∀ t, φ (algebraMap K Ω t) = algebraMap K Ω (α t))
    (y : Ω) (hy : y ∈ K⟮φ y⟯) :
    K⟮y⟯ = K⟮φ y⟯ ∧ minpoly K (φ y) = (minpoly K y).map α := by
  have int (v : Ω) : IsIntegral K v := Algebra.IsIntegral.isIntegral v
  have h : K⟮y⟯ ≤ K⟮φ y⟯ := adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hy)
  have he : aeval (φ y) ((minpoly K y).map α) = 0 := by
    have e : (algebraMap K Ω).comp α = φ.toRingHom.comp (algebraMap K Ω) :=
      RingHom.ext fun t => (comm t).symm
    rw [aeval_def,eval₂_map,e]
    change eval₂ _ (φ.toRingHom y) _ = _
    rw [← hom_eval₂,← aeval_def,minpoly.aeval,map_zero]
  have mon := (minpoly.monic (int y)).map α
  have sm := natDegree_le_natDegree (minpoly.min K (φ y) mon he)
  rw [natDegree_map_eq_of_injective α.injective] at sm
  let : FiniteDimensional K K⟮φ y⟯ := IntermediateField.adjoin.finiteDimensional (int _)
  have eq : K⟮y⟯ = K⟮φ y⟯ := eq_of_le_of_finrank_le h (by
    rw [IntermediateField.adjoin.finrank (int _),IntermediateField.adjoin.finrank (int _)]
    exact sm)
  refine ⟨eq,(eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (int _)) mon
    (minpoly.dvd K _ he) ?_).symm⟩
  rw [natDegree_map_eq_of_injective α.injective,← IntermediateField.adjoin.finrank (int y),
    ← IntermediateField.adjoin.finrank (int (φ y)),eq]
end II174.Deck
