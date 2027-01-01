import CandidateI.Thin.Families

/-!
# Lemma `thininv` (invariance of the limiting support), parts (a) and (b), first assertion

Article I-R9, Section `thindef` (`paper/thin.tex`).

## Model
* Symbols are vectors `u = (u_Θ)_Θ` of formal power series in the variables `X_ℓ`, `ℓ ∈ S`, with
  finitely many nonzero entries (`Θ →₀ MvPowerSeries S K`); the printed entries are fractions in
  `ℛ`, expanded at the origin, so the statements below are proved for every power series (the
  printed objects are a special case). The polynomial vectors (`polyVec`) are the vectors whose
  entries have finitely many monomials (the printed `A`); the image `W` of `U` in `𝒬_S` is
  represented by `U ⊔ polyVec`: two subspaces have the same image iff these coincide.
* `s(a) = ∏_ℓ ℓ^{a_ℓ}` (`dil`), `supp u = {s(a) : [X^a]u_Θ ≠ 0 for some Θ}` (`supp`),
  `𝒮(U) = ⋃_{u ∈ U} supp u` (`suppU`) and `Λ(U) = limSupport S 𝒮(U)` (`Lam`), the limit points of
  `x(s)` as `s → ∞` in `𝒮(U)` (`CandidateI.Thin.Fam.limSupport`).

## Results
* `lam_closed`, `lam_sub_of_sup_eq` / `lam_eq_of_sup_eq`, `lam_empty_iff`: part (a).
* `lam_sup`: part (b), `Λ(U + U') = Λ(U) ∪ Λ(U')`.
Not formalized here: (b) for `PU` (`Λ(PU) ⊂ Λ(U)`, equality for monomials) and (c).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Fam

open Filter Topology

noncomputable section

variable (S : Finset ℕ)

/-! ### Limit sets of subsets of `ℕ` -/

theorem limSupport_union (T₁ T₂ : Set ℕ) :
    limSupport S (T₁ ∪ T₂) = limSupport S T₁ ∪ limSupport S T₂ := by
  ext y
  simp only [limSupport, Set.mem_ofPred_eq, Set.mem_union, MapClusterPt]
  rw [← sup_principal, inf_sup_left, Filter.map_sup, clusterPt_sup]

theorem limSupport_mono {T₁ T₂ : Set ℕ} (h : T₁ ⊆ T₂) : limSupport S T₁ ⊆ limSupport S T₂ :=
  fun _ hy => ClusterPt.mono hy (Filter.map_mono (inf_le_inf_left _ (Filter.principal_mono.mpr h)))

theorem limSupport_finite {F : Set ℕ} (hF : F.Finite) : limSupport S F = ∅ := by
  have hbot : atTop ⊓ 𝓟 F = ⊥ := Filter.inf_principal_eq_bot.mpr (by
    rw [← Nat.cofinite_eq_atTop]
    exact hF.compl_mem_cofinite)
  ext y
  simp only [limSupport, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h
  rw [MapClusterPt, hbot, Filter.map_bot] at h
  exact h.ne (inf_bot_eq _)

theorem limSupport_sub_of_finite {T₁ T₂ F : Set ℕ} (hF : F.Finite) (h : T₁ ⊆ T₂ ∪ F) :
    limSupport S T₁ ⊆ limSupport S T₂ := by
  intro y hy
  have := limSupport_mono S h hy
  rwa [limSupport_union, limSupport_finite S hF, Set.union_empty] at this

theorem limSupport_nonempty (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T)
    (hinf : T.Infinite) : (limSupport S T).Nonempty := by
  have hne : (atTop ⊓ 𝓟 T).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro U hU
    obtain ⟨a, ha⟩ := Filter.mem_atTop_sets.mp hU
    obtain ⟨b, hbT, hab⟩ := hinf.exists_gt a
    exact ⟨b, ha b hab.le, hbT⟩
  have : (Filter.map (xvec S) (atTop ⊓ 𝓟 T)).NeBot := hne.map _
  obtain ⟨y, -, hy⟩ := (simplex_compact S).exists_clusterPt
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (eventually_simplex S hS hT)))
  exact ⟨y, hy⟩

/-! ### Dilations -/

/-- `s(a) = ∏_ℓ ℓ^{a_ℓ}`. -/
def dil (a : S →₀ ℕ) : ℕ := a.prod fun ℓ k => (ℓ : ℕ) ^ k

theorem dil_factorization (hS : ∀ ℓ ∈ S, ℓ.Prime) (a : S →₀ ℕ) :
    (dil S a).factorization = a.mapDomain Subtype.val := by
  have hsupp : ∀ p ∈ (a.mapDomain Subtype.val).support, p.Prime := by
    intro p hp
    obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
    exact hS ℓ ℓ.2
  have e : dil S a = (a.mapDomain Subtype.val).prod (· ^ ·) := by
    unfold dil
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [e, Nat.prod_pow_factorization_eq_self hsupp]

theorem dil_ne_zero (hS : ∀ ℓ ∈ S, ℓ.Prime) (a : S →₀ ℕ) : dil S a ≠ 0 := by
  unfold dil Finsupp.prod
  exact Finset.prod_ne_zero_iff.mpr fun ℓ _ => pow_ne_zero _ (hS ℓ ℓ.2).ne_zero

theorem dil_injective (hS : ∀ ℓ ∈ S, ℓ.Prime) : Function.Injective (dil S) := by
  intro a b h
  have := congrArg Nat.factorization h
  rw [dil_factorization S hS, dil_factorization S hS] at this
  exact Finsupp.mapDomain_injective Subtype.val_injective this

theorem dil_smooth (hS : ∀ ℓ ∈ S, ℓ.Prime) (a : S →₀ ℕ) : (dil S a).primeFactors ⊆ S := by
  intro p hp
  rw [← Nat.support_factorization, dil_factorization S hS] at hp
  obtain ⟨ℓ, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
  exact ℓ.2

/-! ### Supports of symbols -/

variable (K : Type*) [Field K] (Θ : Type*)

/-- `supp u`: the dilations `s(a)` with `[X^a]u_Θ ≠ 0` for some `Θ`. -/
def supp (u : Θ →₀ MvPowerSeries S K) : Set ℕ :=
  {n | ∃ θ a, MvPowerSeries.coeff a (u θ) ≠ 0 ∧ n = dil S a}

/-- `𝒮(U)`: the union of the supports of the elements of `U`. -/
def suppU (U : Submodule K (Θ →₀ MvPowerSeries S K)) : Set ℕ := ⋃ u ∈ U, supp S K Θ u

/-- `Λ(U)`. -/
def Lam (U : Submodule K (Θ →₀ MvPowerSeries S K)) : Set (S → ℝ) := limSupport S (suppU S K Θ U)

/-- Polynomial vectors: every entry has finitely many monomials. -/
def polyVec : Submodule K (Θ →₀ MvPowerSeries S K) where
  carrier := {v | ∀ θ, {a | MvPowerSeries.coeff a (v θ) ≠ 0}.Finite}
  add_mem' := by
    intro v w hv hw θ
    refine ((hv θ).union (hw θ)).subset fun a ha => ?_
    simp only [Set.mem_ofPred_eq, Finsupp.add_apply, map_add] at ha
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    rw [h.1, h.2, add_zero] at ha
    exact ha rfl
  zero_mem' := by
    intro θ
    simp
  smul_mem' := by
    intro c v hv θ
    refine (hv θ).subset fun a ha => ?_
    simp only [Set.mem_ofPred_eq, Finsupp.smul_apply, MvPowerSeries.coeff_smul] at ha ⊢
    exact right_ne_zero_of_mul ha

variable {S K Θ}

theorem supp_add (u v : Θ →₀ MvPowerSeries S K) : supp S K Θ (u + v) ⊆ supp S K Θ u ∪ supp S K Θ v := by
  rintro n ⟨θ, a, ha, rfl⟩
  simp only [Finsupp.add_apply, map_add] at ha
  by_cases hu : MvPowerSeries.coeff a (u θ) = 0
  · rw [hu, zero_add] at ha
    exact Or.inr ⟨θ, a, ha, rfl⟩
  · exact Or.inl ⟨θ, a, hu, rfl⟩

theorem supp_smul (c : K) (u : Θ →₀ MvPowerSeries S K) : supp S K Θ (c • u) ⊆ supp S K Θ u := by
  rintro n ⟨θ, a, ha, rfl⟩
  simp only [Finsupp.smul_apply, MvPowerSeries.coeff_smul] at ha
  exact ⟨θ, a, right_ne_zero_of_mul ha, rfl⟩

theorem supp_sum {ι : Type*} (s : Finset ι) (f : ι → Θ →₀ MvPowerSeries S K) :
    supp S K Θ (∑ i ∈ s, f i) ⊆ ⋃ i ∈ s, supp S K Θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rintro n ⟨θ, a, ha, rfl⟩
    simp at ha
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine (supp_add _ _).trans (Set.union_subset ?_ (ih.trans ?_))
    · exact fun x hx => Set.mem_iUnion₂.mpr ⟨b, Finset.mem_insert_self b s, hx⟩
    · intro x hx
      obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hx⟩

theorem supp_finite {v : Θ →₀ MvPowerSeries S K}
    (hv : v ∈ polyVec S K Θ) : (supp S K Θ v).Finite := by
  classical
  refine (v.support.finite_toSet.biUnion fun θ _ => (hv θ).image (dil S)).subset ?_
  rintro n ⟨θ, a, ha, rfl⟩
  have hθ : θ ∈ v.support := by
    rw [Finsupp.mem_support_iff]
    intro h0
    rw [h0, map_zero] at ha
    exact ha rfl
  exact Set.mem_biUnion (Finset.mem_coe.mpr hθ) ⟨a, ha, rfl⟩

theorem suppU_smooth (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : Submodule K (Θ →₀ MvPowerSeries S K)) :
    Smooth S (suppU S K Θ U) := by
  intro n hn
  obtain ⟨u, -, θ, a, -, rfl⟩ := Set.mem_iUnion₂.mp hn
  exact ⟨dil_ne_zero S hS a, dil_smooth S hS a⟩

/-- `𝒮(U)` is contained in the union of the supports of a finite spanning family. -/
theorem suppU_sub_span (U : Submodule K (Θ →₀ MvPowerSeries S K)) [FiniteDimensional K U] :
    ∃ (n : ℕ) (v : Fin n → U),
      suppU S K Θ U ⊆ ⋃ i, supp S K Θ ((v i : U) : Θ →₀ MvPowerSeries S K) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := K) (M := U)
  refine ⟨n, v, ?_⟩
  intro x hx
  obtain ⟨u, hu, hx⟩ := Set.mem_iUnion₂.mp hx
  have hmem : (⟨u, hu⟩ : U) ∈ Submodule.span K (Set.range v) := by
    rw [hv]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hmem
  have e : u = ∑ i, c i • ((v i : U) : Θ →₀ MvPowerSeries S K) := by
    have := congrArg Subtype.val hc
    rw [Submodule.coe_sum] at this
    simpa using this.symm
  rw [e] at hx
  obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.mp (supp_sum _ _ hx)
  exact Set.mem_iUnion.mpr ⟨i, supp_smul _ _ hi⟩

/-! ### Lemma `thininv` -/

/-- **Lemma `thininv`(a)**: `Λ(U)` is closed. -/
theorem lam_closed (U : Submodule K (Θ →₀ MvPowerSeries S K)) : IsClosed (Lam S K Θ U) :=
  limSupport_closed S _

/-- **Lemma `thininv`(a)**: `Λ(U)` depends only on the image of `U` in `𝒬_S` (one inclusion). -/
theorem lam_sub_of_sup_eq (U U' : Submodule K (Θ →₀ MvPowerSeries S K))
    [FiniteDimensional K U] (h : U ⊔ polyVec S K Θ = U' ⊔ polyVec S K Θ) :
    Lam S K Θ U ⊆ Lam S K Θ U' := by
  obtain ⟨n, b, hb⟩ := suppU_sub_span U
  have hmem : ∀ i, ∃ u' ∈ U', ∃ w ∈ polyVec S K Θ, u' + w = (b i : Θ →₀ MvPowerSeries S K) := by
    intro i
    have : (b i : Θ →₀ MvPowerSeries S K) ∈ U' ⊔ polyVec S K Θ := by
      rw [← h]
      exact Submodule.mem_sup_left (b i).2
    exact Submodule.mem_sup.mp this
  choose u' hu' w hw hsum using hmem
  refine limSupport_sub_of_finite S (F := ⋃ i, supp S K Θ (w i))
    (Set.finite_iUnion fun i => supp_finite (hw i)) ?_
  refine hb.trans (Set.iUnion_subset fun i => ?_)
  rw [← hsum i]
  refine (supp_add _ _).trans (Set.union_subset_union ?_ fun x hx => Set.mem_iUnion.mpr ⟨i, hx⟩)
  exact fun x hx => Set.mem_iUnion₂.mpr ⟨u' i, hu' i, hx⟩

/-- **Lemma `thininv`(a)**: `Λ(U)` depends only on the image of `U` in `𝒬_S`. -/
theorem lam_eq_of_sup_eq (U U' : Submodule K (Θ →₀ MvPowerSeries S K))
    [FiniteDimensional K U] [FiniteDimensional K U']
    (h : U ⊔ polyVec S K Θ = U' ⊔ polyVec S K Θ) : Lam S K Θ U = Lam S K Θ U' :=
  le_antisymm (lam_sub_of_sup_eq U U' h) (lam_sub_of_sup_eq U' U h.symm)

/-- **Lemma `thininv`(a)**: `Λ(U)` is empty iff the image of `U` in `𝒬_S` is zero. -/
theorem lam_empty_iff (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : Submodule K (Θ →₀ MvPowerSeries S K))
    [FiniteDimensional K U] : Lam S K Θ U = ∅ ↔ U ≤ polyVec S K Θ := by
  constructor
  · intro h u hu
    by_contra hnot
    have hnot' : ¬ ∀ θ, {a | MvPowerSeries.coeff a (u θ) ≠ 0}.Finite := hnot
    obtain ⟨θ, hθ⟩ := not_forall.mp hnot'
    have hinf : (suppU S K Θ U).Infinite := by
      refine Set.Infinite.mono ?_ ((Set.infinite_image_iff (dil_injective S hS).injOn).mpr hθ)
      rintro n ⟨a, ha, rfl⟩
      exact Set.mem_iUnion₂.mpr ⟨u, hu, θ, a, ha, rfl⟩
    obtain ⟨y, hy⟩ := limSupport_nonempty S hS (suppU_smooth hS U) hinf
    have : y ∈ Lam S K Θ U := hy
    rw [h] at this
    exact this
  · intro h
    obtain ⟨n, b, hb⟩ := suppU_sub_span U
    have hfin : (suppU S K Θ U).Finite :=
      (Set.finite_iUnion fun i => supp_finite (h (b i).2)).subset hb
    exact limSupport_finite S hfin

/-- **Lemma `thininv`(b)**, first assertion: `Λ(U + U') = Λ(U) ∪ Λ(U')`. -/
theorem lam_sup (U U' : Submodule K (Θ →₀ MvPowerSeries S K)) :
    Lam S K Θ (U ⊔ U') = Lam S K Θ U ∪ Lam S K Θ U' := by
  have e : suppU S K Θ (U ⊔ U') = suppU S K Θ U ∪ suppU S K Θ U' := by
    apply le_antisymm
    · intro n hn
      obtain ⟨u, hu, hn⟩ := Set.mem_iUnion₂.mp hn
      obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.mp hu
      rcases supp_add v v' hn with h | h
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨v, hv, h⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨v', hv', h⟩)
    · refine Set.union_subset ?_ ?_
      · exact Set.biUnion_mono (fun u hu => Submodule.mem_sup_left hu) fun _ _ => le_rfl
      · exact Set.biUnion_mono (fun u hu => Submodule.mem_sup_right hu) fun _ _ => le_rfl
  unfold Lam
  rw [e, limSupport_union]

end

end CandidateI.Thin.Fam
