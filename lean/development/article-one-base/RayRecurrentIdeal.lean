import ScalarRayRelationIdeal

/-! Piecewise syndetic recurrence and stability of the Mahler relation
ideal, as used in Facts 1--3 of Lemma 8.10. -/
namespace ArticleI.Manuscript

set_option autoImplicit false

theorem RayPiecewiseSyndetic.mono {X Y : Set ℕ} (h : RayPiecewiseSyndetic X) (sub : X ⊆ Y) :
    RayPiecewiseSyndetic Y := by
  obtain ⟨B, many⟩ := h
  refine ⟨B, fun L => ?_⟩
  obtain ⟨a, span⟩ := many L
  refine ⟨a, fun n lb ub => ?_⟩
  obtain ⟨t, ht, nt, tn⟩ := span n lb ub
  exact ⟨t, sub ht, nt, tn⟩

/-- A map of uniformly bounded displacement preserves piecewise
syndeticity of its domain. The map can be defined just on that domain. -/
theorem RayPiecewiseSyndetic.boundedImage {Z : Set ℕ} (h : RayPiecewiseSyndetic Z)
    (f : Z → ℕ) (D : ℕ) (bound : ∀ t : Z, t.val ≤ f t + D ∧ f t ≤ t.val + D) :
    RayPiecewiseSyndetic (Set.range f) := by
  obtain ⟨B, many⟩ := h
  refine ⟨B + 2*D, fun L => ?_⟩
  obtain ⟨a, span⟩ := many (L+D)
  refine ⟨a, fun n lb ub => ?_⟩
  obtain ⟨t, ht, nt, tn⟩ := span (n+D) (by omega) (by omega)
  obtain ⟨low, high⟩ := bound ⟨t, ht⟩
  change t ≤ f ⟨t, ht⟩ + D at low
  change f ⟨t, ht⟩ ≤ t + D at high
  exact ⟨f ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, by omega, by omega⟩

private theorem fixedGap {Z : Set ℕ} (h : ¬RayPiecewiseSyndetic Z) (D : ℕ) :
    ∃ L : ℕ, ∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ n ≤ a+L ∧
      ∀ t ∈ Z, n ≤ t → n+D < t := by
  classical
  by_contra failure
  apply h
  refine ⟨D, fun L => ?_⟩
  have candidate : ¬∀ a : ℕ, ∃ n : ℕ, a ≤ n ∧ n ≤ a+L ∧
      ∀ t ∈ Z, n ≤ t → n+D < t := fun gap => failure ⟨L, gap⟩
  obtain ⟨a, noGap⟩ := not_forall.mp candidate
  refine ⟨a, fun n lower upper => ?_⟩
  by_contra noPoint
  apply noGap
  refine ⟨n, lower, upper, fun t ht nt => ?_⟩
  by_contra ntD
  exact noPoint ⟨t, ht, nt, by omega⟩

/-- Partition regularity, proved by finding a gap in one colour
inside a long interval for the union. -/
theorem RayPiecewiseSyndetic.union_iff {X Y : Set ℕ} :
    RayPiecewiseSyndetic (X ∪ Y) ↔ RayPiecewiseSyndetic X ∨ RayPiecewiseSyndetic Y := by
  constructor
  · intro h
    by_cases hX : RayPiecewiseSyndetic X
    · exact Or.inl hX
    right
    obtain ⟨B, many⟩ := h
    refine ⟨B, fun L => ?_⟩
    obtain ⟨M, gap⟩ := fixedGap hX (L+B)
    obtain ⟨a, span⟩ := many (L+M)
    obtain ⟨b, ab, ba, avoid⟩ := gap a
    refine ⟨b, fun n lb ub => ?_⟩
    obtain ⟨t, ht, nt, tn⟩ := span n (by omega) (by omega)
    exact ⟨t, ht.resolve_left (fun h => by have := avoid t h (by omega); omega), nt, tn⟩
  · rintro (h | h)
    · exact h.mono Set.subset_union_left
    · exact h.mono Set.subset_union_right

theorem RayPiecewiseSyndetic.exists_mem_finset {A : Type} (s : Finset A) (f : A → Set ℕ)
    (h : RayPiecewiseSyndetic (⋃ a ∈ s, f a)) : ∃ a ∈ s, RayPiecewiseSyndetic (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      obtain ⟨B, long⟩ := h
      obtain ⟨a, span⟩ := long 0
      obtain ⟨t, ht, _, _⟩ := span a le_rfl (by simp)
      simp at ht
  | insert a s ha smaller =>
      have eq : (⋃ u ∈ insert a s, f u) = f a ∪ ⋃ u ∈ s, f u := by
        ext t
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_insert]
        constructor
        · rintro ⟨u, rfl | hu, hx⟩
          · exact Or.inl hx
          · exact Or.inr ⟨u, hu, hx⟩
        · rintro (hx | ⟨u, hu, hx⟩)
          · exact ⟨a, Or.inl rfl, hx⟩
          · exact ⟨u, Or.inr hu, hx⟩
      rw [eq, RayPiecewiseSyndetic.union_iff] at h
      rcases h with ha' | hs
      · exact ⟨a, Finset.mem_insert_self _ _, ha'⟩
      · obtain ⟨u, hu, prop⟩ := smaller hs
        exact ⟨u, Finset.mem_insert_of_mem hu, prop⟩

/-- Return times separated by at least e, with bounded excess,
form a piecewise syndetic set for one uniform excess bound. -/
theorem RayPiecewiseSyndetic.returns {Z : Set ℕ} (h : RayPiecewiseSyndetic Z) :
    ∃ B : ℕ, ∀ e : ℕ,
      RayPiecewiseSyndetic {t ∈ Z | ∃ u ∈ Z, t+e ≤ u ∧ u ≤ t+e+B} := by
  obtain ⟨B, many⟩ := h
  refine ⟨B, fun e => ⟨B, fun L => ?_⟩⟩
  obtain ⟨a, span⟩ := many (L+B+e)
  refine ⟨a, fun n lb ub => ?_⟩
  obtain ⟨t, ht, nt, tn⟩ := span n lb (by omega)
  obtain ⟨u, hu, tu, ut⟩ := span (t+e) (by omega) (by omega)
  exact ⟨t, ⟨ht, u, hu, tu, ut⟩, nt, tn⟩

/-- Each return window contains a single depth displacement attained
on a piecewise syndetic set. The excess B is fixed before the
requested spacing e. -/
theorem raySchedule_recurrentDisplacement {I : Type} [Fintype I] (θ : I → ℝ)
    (positive : ∀ i, 0 < θ i) (k : ℕ → I → ℕ) (E : ℕ)
    (mono : ∀ i, Monotone fun t => k t i)
    (error : ∀ t i, |(k t i : ℝ) - t * θ i| ≤ E)
    {Z : Set ℕ} (large : RayPiecewiseSyndetic Z) :
    ∃ B : ℕ, ∀ e : ℕ, ∃ d : I → ℕ,
      RayPiecewiseSyndetic {t ∈ Z |
        ∃ u ∈ Z, t+e ≤ u ∧ u ≤ t+e+B ∧ ∀ i, k u i = k t i + d i} := by
  classical
  obtain ⟨B, returns⟩ := large.returns
  refine ⟨B, fun e => ?_⟩
  let D (i : I) := ⌈((e+B : ℕ) : ℝ) * θ i + 2 * (E : ℝ)⌉₊
  let W := (i : I) → Fin (D i + 1)
  let cell (a : W) := {t ∈ Z |
    ∃ u ∈ Z, t+e ≤ u ∧ u ≤ t+e+B ∧ ∀ i, k u i = k t i + (a i).val}
  have cover : {t ∈ Z | ∃ u ∈ Z, t+e ≤ u ∧ u ≤ t+e+B} ⊆
      ⋃ a ∈ (Finset.univ : Finset W), cell a := by
    rintro t ⟨ht, u, hu, tu, ut⟩
    have order (i : I) : k t i ≤ k u i := mono i (show t ≤ u by omega)
    have cap (i : I) : k u i - k t i ≤ D i := by
      have upper : ((k u i-k t i : ℕ) : ℝ) ≤ ((e+B : ℕ) : ℝ) * θ i + 2 * (E : ℝ) := by
        rw [Nat.cast_sub (order i)]
        have slope := mul_le_mul_of_nonneg_right
          (show (u : ℝ) ≤ t + (e+B : ℕ) by exact_mod_cast (show u ≤ t+(e+B) by omega))
          (positive i).le
        linarith [(abs_le.mp (error u i)).2, (abs_le.mp (error t i)).1]
      exact Nat.cast_le.mp (upper.trans (Nat.le_ceil _))
    let a (i : I) : Fin (D i+1) := ⟨k u i-k t i, by have := cap i; omega⟩
    exact Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ht, u, hu, tu, ut,
      fun i => by
        change k u i = k t i + (k u i-k t i)
        have := order i
        omega⟩⟩
  obtain ⟨a, _, many⟩ := RayPiecewiseSyndetic.exists_mem_finset
    (Finset.univ : Finset W) cell ((returns e).mono cover)
  exact ⟨fun i => (a i).val, many⟩

/-- Forward and reverse membership for one recurrent translation.
The comparison of evaluations is an equality on every matched
pair of times. The bounded-image argument controls the reverse step. -/
theorem stableOrbitRelationIdeal_recurrent {A U : Type} [CommRing A]
    (ev : ℕ → A →+* ℂ) (rows : ℕ → U → ℂ) {Z Y : Set ℕ}
    (subset : Y ⊆ Z) (large : RayPiecewiseSyndetic Y)
    (stable : ∀ X ⊆ Z, RayPiecewiseSyndetic X → orbitRelationIdeal ev rows X = orbitRelationIdeal ev rows Z)
    (next : Y → ℕ) (nextInZ : ∀ t, next t ∈ Z)
    (D : ℕ) (bound : ∀ t : Y, t.val ≤ next t + D ∧ next t ≤ t.val + D)
    (σ : MvPolynomial U A →+* MvPolynomial U A)
    (regular : ∀ t : Y, ∀ P : MvPolynomial U A,
      MvPolynomial.eval₂Hom (ev t) (rows t) (σ P) =
        MvPolynomial.eval₂Hom (ev (next t)) (rows (next t)) P)
    (P : MvPolynomial U A) :
    σ P ∈ orbitRelationIdeal ev rows Z ↔ P ∈ orbitRelationIdeal ev rows Z := by
  constructor
  · intro hp
    rw [← stable (Set.range next) (by rintro _ ⟨t,rfl⟩; exact nextInZ t)
      (large.boundedImage next D bound)]
    apply (mem_orbitRelationIdeal ev rows (Set.range next) P).mpr
    rintro _ ⟨t, rfl⟩
    rw [← regular t]
    exact (mem_orbitRelationIdeal ev rows Z (σ P)).mp hp t (subset t.property)
  · intro hp
    rw [← stable Y subset large]
    apply (mem_orbitRelationIdeal ev rows Y (σ P)).mpr
    intro t ht
    rw [regular ⟨t,ht⟩]
    exact (mem_orbitRelationIdeal ev rows Z P).mp hp (next ⟨t,ht⟩) (nextInZ ⟨t,ht⟩)

end ArticleI.Manuscript
