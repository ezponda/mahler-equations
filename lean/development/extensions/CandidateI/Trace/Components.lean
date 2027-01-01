import CandidateI.Thin.FinalBasis
import CandidateI.Trace.Pieces

/-!
# Proposition 9.3 (a): components of the trace and factors of the denominator

Article I, Proposition 9.3 (`thintest`) (a). Let `Q`, `Q(0) = 1`, be a common denominator of the
entries of a list, `p ∈ S` and `D = Q|_{X_p = 0}`. The trace at `p` has at most as many connected
components as `D` has distinct irreducible factors (`components_le`). Hence a totally disconnected
trace is finite (`finite_of_totallyDisconnected`), with no further hypothesis.

* `card_components_le`: a space on which every continuous map onto `Fin n` has `n ≤ m` has at most `m`
  connected components.
Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Thin.TraceTest
open scoped Classical

namespace CandidateI.Trace.Components
noncomputable section

open CandidateI.Trace.Directions CandidateI.Trace.Pieces

/-! ### Counting components by clopen partitions -/

/-- If every continuous map of `X` onto `Fin n` has `n ≤ m`, then `X` has at most `m` connected
components. (Take `n` maximal: a fibre that is not connected splits in two.) -/
theorem card_components_le {X : Type} [TopologicalSpace X] {m : ℕ}
    (h : ∀ (n : ℕ) (f : X → Fin n), Continuous f → Function.Surjective f → n ≤ m) :
    Finite (ConnectedComponents X) ∧ Nat.card (ConnectedComponents X) ≤ m := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have : IsEmpty (ConnectedComponents X) :=
      ⟨fun c => by
        obtain ⟨x, -⟩ := ConnectedComponents.surjective_coe c
        exact hX.false x⟩
    exact ⟨inferInstance, by simp⟩
  let P : ℕ → Prop := fun n => ∃ f : X → Fin n, Continuous f ∧ Function.Surjective f
  have P1 : P 1 := ⟨fun _ => 0, continuous_const, fun i => ⟨hX.some, (Subsingleton.elim _ _)⟩⟩
  have hbound : ∀ n, P n → n ≤ m := fun n ⟨f, hf, hs⟩ => h n f hf hs
  obtain ⟨n, ⟨f, hf, hsurj⟩, notP⟩ : ∃ n, P n ∧ ¬ P (n + 1) :=
    ⟨Nat.findGreatest P m, Nat.findGreatest_spec (hbound 1 P1) P1, fun h1 =>
      absurd (Nat.le_findGreatest (hbound _ h1) h1) (by omega)⟩
  -- the fibres are preconnected
  have conn : ∀ i : Fin n, IsPreconnected (f ⁻¹' {i}) := by
    intro i
    have clo : IsClopen (f ⁻¹' {i}) := (isClopen_discrete {i}).preimage hf
    by_contra hcon
    rw [isPreconnected_iff_subset_of_fully_disjoint_closed clo.isClosed] at hcon
    push Not at hcon
    obtain ⟨u, v, hu, hv, huv, hdisj, hnu, hnv⟩ := hcon
    apply notP
    have clo' : IsClopen (f ⁻¹' {i} ∩ u) := by
      refine ⟨clo.isClosed.inter hu, ?_⟩
      have e : (f ⁻¹' {i} ∩ u) = ((f ⁻¹' {i})ᶜ ∪ v)ᶜ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_or, not_not]
        refine and_congr_right fun hx => ⟨fun h1 h2 => Set.disjoint_left.mp hdisj h1 h2, fun h1 => ?_⟩
        exact (huv hx).resolve_right h1
      rw [e]
      exact (clo.compl.isClosed.union hv).isOpen_compl
    refine ⟨fun x => if x ∈ f ⁻¹' {i} ∩ u then Fin.last n else (f x).castSucc, ?_, ?_⟩
    · refine Continuous.if (fun a ha => ?_) continuous_const (continuous_of_discreteTopology.comp hf)
      have : frontier {x | x ∈ f ⁻¹' {i} ∩ u} = ∅ := clo'.frontier_eq
      rw [this] at ha
      exact absurd ha (Set.notMem_empty a)
    · intro c
      refine Fin.lastCases ?_ (fun c => ?_) c
      · obtain ⟨x, hx, hxv⟩ := Set.not_subset.mp hnv
        exact ⟨x, ite_eq_left ⟨hx, (huv hx).resolve_right hxv⟩⟩
      · by_cases hc : c = i
        · obtain ⟨x, hx, hxu⟩ := Set.not_subset.mp hnu
          refine ⟨x, (ite_eq_right fun h1 => hxu h1.2).trans ?_⟩
          rw [hc]
          exact congrArg Fin.castSucc hx
        · obtain ⟨x, hx⟩ := hsurj c
          refine ⟨x, (ite_eq_right fun h1 => hc ?_).trans (congrArg Fin.castSucc hx)⟩
          rw [← hx]
          exact h1.1
  -- so the components are separated by `f`
  have inj : Function.Injective hf.connectedComponentsLift := by
    intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have hxy : f x = f y := hab
    refine ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq ?_)
    exact (conn (f x)).subset_connectedComponent rfl hxy.symm
  have fin : Finite (ConnectedComponents X) := Finite.of_injective _ inj
  refine ⟨fin, (Nat.card_le_card_of_injective _ inj).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  exact hbound n ⟨f, hf, hsurj⟩

/-- A totally disconnected set with finitely many connected components is finite. -/
theorem finite_of_finite_components {X : Type} [TopologicalSpace X] {T : Set X}
    (htd : IsTotallyDisconnected T) (hfin : Finite (ConnectedComponents T)) : T.Finite := by
  have td : TotallyDisconnectedSpace T :=
    totallyDisconnectedSpace_subtype_iff.mpr htd
  have inj : Function.Injective (ConnectedComponents.mk : T → ConnectedComponents T) := by
    intro x y hxy
    have h := ConnectedComponents.coe_eq_coe.mp hxy
    rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h
    exact Set.singleton_injective h
  exact Set.finite_coe_iff.mp (Finite.of_injective _ inj)

/-! ### Irreducible factors -/

variable {S : Alphabet}

/-- The irreducible factors of `D`, normalized by the value `1` at the origin. If `D(0) = 1`, every
irreducible factor of `D` is a unit times exactly one of them. -/
def factorSet (D : MvPolynomial S K) : Set (MvPolynomial S K) :=
  {ϖ | Irreducible ϖ ∧ ϖ ∣ D ∧ constantCoeff ϖ = 1}

/-- The normalized form of an irreducible factor. -/
theorem exists_normalized {D : MvPolynomial S K} (hD : D.coeff 0 = 1) {ϖ : MvPolynomial S K}
    (irr : Irreducible ϖ) (h : ϖ ∣ D) :
    ∃ ϖ' ∈ factorSet D, Associated ϖ ϖ' := by
  have h0 : constantCoeff ϖ ≠ 0 := by
    intro h0
    obtain ⟨q, rfl⟩ := h
    rw [← constantCoeff_eq, map_mul, h0, zero_mul] at hD
    exact zero_ne_one hD
  have hu : IsUnit (C (constantCoeff ϖ)⁻¹ : MvPolynomial S K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero h0)).map C
  have ass : Associated ϖ (ϖ * C (constantCoeff ϖ)⁻¹) := associated_mul_unit_right _ _ hu
  refine ⟨ϖ * C (constantCoeff ϖ)⁻¹, ⟨ass.irreducible irr, ass.symm.dvd.trans h, ?_⟩, ass⟩
  rw [map_mul, constantCoeff_C, mul_inv_cancel₀ h0]

theorem factorSet_finite {D : MvPolynomial S K} (hD : D ≠ 0) : (factorSet D).Finite := by
  have h : ∀ ϖ : factorSet D, ∃ q ∈ UniqueFactorizationMonoid.factors D, Associated ϖ.1 q :=
    fun ϖ => UniqueFactorizationMonoid.exists_mem_factors_of_dvd hD ϖ.2.1 ϖ.2.2.1
  choose q hq ass using h
  have inj : Function.Injective fun ϖ : factorSet D =>
      (⟨q ϖ, Multiset.mem_toFinset.mpr (hq ϖ)⟩ :
        ((UniqueFactorizationMonoid.factors D).toFinset : Finset (MvPolynomial S K))) := by
    intro a b hab
    have e : q a = q b := congrArg Subtype.val hab
    have ab : Associated a.1 b.1 := (ass a).trans (e ▸ (ass b).symm)
    obtain ⟨u, hu⟩ := ab
    obtain ⟨c, hc, huc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
    have h1 := congrArg constantCoeff hu
    rw [map_mul, a.2.2.2, b.2.2.2, huc, constantCoeff_C, one_mul] at h1
    apply Subtype.ext
    rw [← hu, huc, h1, C_1, mul_one]
  exact Set.finite_coe_iff.mp (Finite.of_injective _ inj)

/-! ### Assertion (a) -/

variable {L : Labels} {I : Type} [Fintype I]

omit [Fintype I] in
theorem trace_isCompact (hs : PrimeSet S) (A : I → L → RowRing S) (p : S) :
    IsCompact (trace A p) := by
  have e : trace A p = Fam.limSupport S (listSupport A) ∩ {x | x p = 0} := by
    ext x
    simp only [trace, limitingSupport_eq, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact and_congr_right fun _ => ⟨fun h => h p.2, fun h _ => h⟩
  rw [e]
  exact (Fam.limSupport_compact S hs (listSupport_smooth hs A)).inter_right
    (isClosed_eq (continuous_apply p) continuous_const)

omit [Fintype I] in
/-- A continuous map of the trace to a finite set is constant at small distances. -/
theorem exists_separation (hs : PrimeSet S) (A : I → L → RowRing S) (p : S) {n : ℕ}
    (f : trace A p → Fin n) (hf : Continuous f) :
    ∃ δ > 0, ∀ x y : trace A p, f x ≠ f y → 4 * δ ≤ dist (x : S → ℝ) y := by
  have : CompactSpace (trace A p) := isCompact_iff_compactSpace.mp (trace_isCompact hs A p)
  let g : trace A p → ℝ := fun x => ((f x : ℕ) : ℝ)
  have hg : Continuous g := (continuous_of_discreteTopology (f := fun i : Fin n => ((i : ℕ) : ℝ))).comp hf
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) 1 one_pos
  refine ⟨η / 4, by positivity, fun x y hxy => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have h1 := h (a := x) (b := y) (by rw [Subtype.dist_eq]; linarith)
  rw [Real.dist_eq] at h1
  apply hxy
  apply Fin.ext
  have h2 : |((f x : ℕ) : ℤ) - ((f y : ℕ) : ℤ)| < 1 := by
    have h3 : ((|((f x : ℕ) : ℤ) - ((f y : ℕ) : ℤ)| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast
      exact h1
    exact Int.cast_lt.mp h3
  have h3 := Int.abs_lt_one_iff.mp h2
  omega

/-- A partition of the trace into `n` nonempty closed pieces gives `n` distinct irreducible factors
of `D`. -/
theorem pieces_le (hs : PrimeSet S) {A : I → L → RowRing S} (d : Denominator A) (pS : S) {n : ℕ}
    (f : trace A pS → Fin n) (hf : Continuous f) (hsurj : Function.Surjective f) :
    n ≤ (factorSet (d.D pS)).ncard := by
  obtain ⟨δ, hδ, hsep⟩ := exists_separation hs A pS f hf
  obtain ⟨R, hR⟩ := exists_large hs d pS hδ
  let Z : Fin n → Set (S → ℝ) := fun i => {x | ∃ h : x ∈ trace A pS, f ⟨x, h⟩ = i}
  have sep : ∀ i, Separated A pS (Z i) δ := by
    intro i
    refine ⟨fun x hx => hx.1, ?_⟩
    rintro x ⟨hx, hfx⟩ y hy hyZ
    exact hsep ⟨x, hx⟩ ⟨y, hy⟩ fun h => hyZ ⟨hy, h ▸ hfx⟩
  have ne : ∀ i, (Z i).Nonempty := fun i => by
    obtain ⟨x, hx⟩ := hsurj i
    exact ⟨x.1, x.2, hx⟩
  choose i j k U V rel dvd eq nu using fun c => piece_nonunit hs d hδ (sep c) hR (ne c)
  have hV0 : ∀ c, V c ≠ 0 := fun c h => by
    have := dvd c
    rw [h, zero_dvd_iff] at this
    exact pow_ne_zero _ (d.D_ne_zero pS) this
  choose ϖ irr hϖ using fun c => WfDvdMonoid.exists_irreducible_factor (nu c) (hV0 c)
  choose ϖ' mem ass using fun c =>
    exists_normalized (d.coeff_D_zero pS) (irr c) (dvd_of_dvd_pow (irr c) (hϖ c) (dvd c))
  have inj : Function.Injective ϖ' := by
    intro a b hab
    by_contra hne
    have near : ∀ c : Fin n, ∀ x, MvPowerSeries.coeff x (piece A pS (Z c) δ R (i c) (j c) (k c)) ≠ 0 →
        x pS = k c ∧ dir (x.erase pS) ∈ Metric.thickening δ (Z c) := fun c x hx =>
      ⟨(coeff_part_ne.mp hx).1.1, (coeff_part_ne.mp hx).1.2.2⟩
    refine no_common_factor hs hδ (pS := pS) (Z₁ := Z a) (Z₂ := Z b) ?_ (near a) (near b)
      (rel a) (rel b) (eq a) (eq b) (irr a) (hϖ a) ?_
    · rintro x ⟨hx, hfx⟩ y ⟨hy, hfy⟩
      exact hsep ⟨x, hx⟩ ⟨y, hy⟩ (by rw [hfx, hfy]; exact hne)
    · exact (((ass a).trans (hab ▸ (ass b).symm)).dvd).trans (hϖ b)
  have h1 := Set.ncard_le_ncard (Set.range_subset_iff.mpr mem)
    (factorSet_finite (d.D_ne_zero pS))
  rwa [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin] at h1

/-- **Proposition 9.3 (a)** (label `thintest`). Let `Q`, `Q(0) = 1`, be a common denominator of the
entries of a list, let `p ∈ S` and let `D` be the restriction of `Q` to `X_p = 0`. The trace at `p`
has at most as many connected components as `D` has distinct irreducible factors; in particular
their number is finite. The factors are normalized by `ϖ(0) = 1`.
Uses: none.
Difference: stronger. `Q` is any common denominator with `Q(0) = 1`; the least common multiple of the
reduced denominators is one, and any other gives a multiple of its `D`. The polynomials are taken in
all the variables of `S`; `D` does not contain `X_p`, and neither do its factors. -/
theorem components_le (hs : PrimeSet S) (A : I → L → RowRing S) (Q : MvPolynomial S K)
    (one : constantCoeff Q = 1) (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N)
    {p : ℕ} (hp : p ∈ S) :
    Finite (ConnectedComponents (trace A p)) ∧
      Nat.card (ConnectedComponents (trace A p)) ≤ (factorSet (restrictP ⟨p, hp⟩ Q)).ncard := by
  choose N eq using num
  exact card_components_le fun n f hf hsurj => pieces_le hs ⟨Q, N, one, eq⟩ ⟨p, hp⟩ f hf hsurj

/-- **Proposition 9.3 (b), (ii) ⇒ (i)**: a totally disconnected trace is finite.
Uses: none.
Difference: none. -/
theorem finite_of_totallyDisconnected (hs : PrimeSet S) (A : I → L → RowRing S) (Q : MvPolynomial S K)
    (one : constantCoeff Q = 1) (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N)
    {p : ℕ} (hp : p ∈ S) (htd : IsTotallyDisconnected (trace A p)) : (trace A p).Finite :=
  finite_of_finite_components htd (components_le hs A Q one num hp).1

end
end CandidateI.Trace.Components
