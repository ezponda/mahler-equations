import AppendixA.Cut.Hyp
import AppendixA.Cut.Points
import AppendixA.Order.Cut

/-!
# Run 192 · the projections of the cut

For `X` prime, `Q ∉ X` and `J = X + (Q) ≠ (1)`: linear forms `U₁, …, U_e` and `u` with
`dim X = e + 1`, every coordinate monic over `C[U]` modulo `J` (so `U` is finite on the cut),
and `(U, u)` a graded Noether normalization of `C[x]/X` (Corte.md, steps (1)–(2) of round 188).
-/

noncomputable section

namespace A192

open MvPolynomial OAI.NumberTheory.Transcendence.PeriodRelations.Groebner A173 A152 A158 A186

variable {C : Type*} [Field C] {σ : Type*} [Fintype σ]

lemma totalDegree_le_one_of_mem_span {f : MvPolynomial σ C}
    (hf : f ∈ Submodule.span C (Set.range (X : σ → MvPolynomial σ C))) : f.totalDegree ≤ 1 := by
  have : Submodule.span C (Set.range (X : σ → MvPolynomial σ C)) ≤ restrictTotalDegree σ C 1 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree, totalDegree_X]
  exact (mem_restrictTotalDegree _ _ _).mp (this hf)

lemma mk_mem_gen_of_mem_span (I : Ideal (MvPolynomial σ C)) {f : MvPolynomial σ C}
    (hf : f ∈ Submodule.span C (Set.range (X : σ → MvPolynomial σ C))) :
    Ideal.Quotient.mk I f ∈ gen (k := C) (coord I) := by
  have : (Submodule.span C (Set.range (X : σ → MvPolynomial σ C))).map
      (Ideal.Quotient.mkₐ C I).toLinearMap ≤ gen (k := C) (coord I) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨i, rfl⟩
    exact mem_gen (coord I) i
  exact this ⟨f, hf, rfl⟩

lemma hyall_coord (I : Ideal (MvPolynomial σ C)) :
    ∀ a : MvPolynomial σ C ⧸ I, ∃ m, a ∈ productsLe C (coord I) m := fun a => by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact ⟨_, mem_productsLe_coord I r⟩

lemma dim_of_indep {I : Ideal (MvPolynomial σ C)} (hI : I ≠ ⊤) {e : ℕ}
    (zh : Fin e → MvPolynomial σ C)
    (hcov : GCover C (coord I) (fun j => Ideal.Quotient.mk I (zh j)))
    (hind : AlgebraicIndependent C (fun j => Ideal.Quotient.mk I (zh j))) :
    ringKrullDim (MvPolynomial σ C ⧸ I) = e := by
  obtain ⟨G, hG⟩ := hcov.cover
  have hint0 := isIntegral_cover (coord I) (hyall_coord I) _ G hG
  have hint : ∀ a, (phiP zh I).IsIntegralElem a := fun a => by
    have := hint0 a; rwa [aeval_mk_eq_phiP] at this
  rw [dim_eq_of_integral zh I hI hint]
  have hker : RingHom.ker (phiP zh I) = ⊥ := by
    rw [← aeval_mk_eq_phiP]
    exact (RingHom.injective_iff_ker_eq_bot _).mp hind
  rw [hker, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), dim_mvPolynomial_fin]

lemma monicOver_of_cover {J : Ideal (MvPolynomial σ C)} {e : ℕ} (U : Fin e → MvPolynomial σ C)
    (h : GCover C (coord J) (fun j => Ideal.Quotient.mk J (U j))) : MonicOver J U := by
  intro i
  obtain ⟨G, hG⟩ := h.cover
  obtain ⟨P, hPm, hP⟩ := isIntegral_cover (coord J) (hyall_coord J) _ G hG (coord J i)
  refine ⟨P, hPm, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h1 := Polynomial.hom_eval₂ P (aeval U : MvPolynomial (Fin e) C →ₐ[C] _).toRingHom
    (Ideal.Quotient.mk J) (X i)
  rw [h1]
  have h2 : (Ideal.Quotient.mk J).comp (aeval U : MvPolynomial (Fin e) C →ₐ[C] _).toRingHom =
      (aeval fun j => Ideal.Quotient.mk J (U j) :
        MvPolynomial (Fin e) C →ₐ[C] MvPolynomial σ C ⧸ J).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp [Ideal.Quotient.mk_algebraMap]; rfl
    · simp
  rw [h2]
  exact hP

/-- **The projections.** -/
theorem noether_data [Infinite C] {X : Ideal (MvPolynomial σ C)} (hX : X.IsPrime)
    {Q : MvPolynomial σ C} (hQ : Q ∉ X) (hJ : X ⊔ Ideal.span {Q} ≠ ⊤) :
    ∃ (e : ℕ) (U : Fin e → MvPolynomial σ C) (u : MvPolynomial σ C),
      dim X = ((e + 1 : ℕ) : WithBot ℕ∞) ∧
      (∀ j, U j ∈ Submodule.span C (Set.range (MvPolynomial.X : σ → MvPolynomial σ C))) ∧
      u ∈ Submodule.span C (Set.range (MvPolynomial.X : σ → MvPolynomial σ C)) ∧
      MonicOver (X ⊔ Ideal.span {Q}) U ∧
      GCover C (coord X) (Fin.snoc (fun j => Ideal.Quotient.mk X (U j)) (Ideal.Quotient.mk X u) :
        Fin (e + 1) → MvPolynomial σ C ⧸ X) := by
  classical
  set J := X ⊔ Ideal.span {Q} with hJdef
  haveI : Nontrivial (MvPolynomial σ C ⧸ X) := Ideal.Quotient.nontrivial_iff.mpr hX.ne_top
  obtain ⟨e', z, hz, hzs, hcov⟩ := gnoether (k := C) (coord X)
  -- linear lifts
  have hlift : ∀ j, ∃ w : MvPolynomial σ C,
      w ∈ Submodule.span C (Set.range (MvPolynomial.X : σ → MvPolynomial σ C)) ∧ Ideal.Quotient.mk X w = z j := by
    intro j
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp (hzs j)
    refine ⟨∑ i, c i • MvPolynomial.X i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), ?_⟩
    show Ideal.Quotient.mkₐ C X (∑ i, c i • MvPolynomial.X i) = z j
    rw [map_sum, ← hc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  choose zh hzh1 hzh using hlift
  have hzeq : z = fun j => Ideal.Quotient.mk X (zh j) := funext fun j => (hzh j).symm
  subst hzeq
  have hdimX := dim_of_indep hX.ne_top zh hcov hz
  -- the cut has smaller dimension
  have hXJ : X < J := by
    refine lt_of_le_of_ne le_sup_left fun h => hQ ?_
    rw [h]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self Q)
  have hdimJ := dim_succ_le_of_lt hXJ
  rw [hdimX] at hdimJ
  have hJ0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ C ⧸ J) := by
    haveI : Nontrivial (MvPolynomial σ C ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJ
    exact ringKrullDim_nonneg_of_nontrivial
  obtain ⟨e, rfl⟩ : ∃ e, e' = e + 1 := by
    rcases e' with _ | e
    · exfalso
      have := (add_le_add hJ0 (le_refl 1)).trans hdimJ
      norm_num at this
    · exact ⟨e, rfl⟩
  -- the images in `C[x]/J` are dependent
  set f : (MvPolynomial σ C ⧸ X) →ₐ[C] (MvPolynomial σ C ⧸ J) :=
    Ideal.Quotient.factorₐ C (le_sup_left : X ≤ J) with hf
  have hfmk : ∀ a, f (Ideal.Quotient.mk X a) = Ideal.Quotient.mk J a := fun a => rfl
  have hcovJ : GCover C (coord J) (fun j => Ideal.Quotient.mk J (zh j)) := by
    have := hcov.map f
    have h1 : f ∘ coord X = coord J := funext fun i => hfmk _
    have h2 : (f ∘ fun j => Ideal.Quotient.mk X (zh j)) = fun j => Ideal.Quotient.mk J (zh j) :=
      funext fun j => hfmk _
    rwa [h1, h2] at this
  have hdep : ¬AlgebraicIndependent C (fun j => Ideal.Quotient.mk J (zh j)) := by
    intro hind
    have := dim_of_indep hJ zh hcovJ hind
    rw [this] at hdimJ
    have h3 : ((e + 1 + 1 : ℕ) : WithBot ℕ∞) ≤ ((e + 1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hdimJ
    have := WithBot.coe_le_coe.mp h3
    norm_cast at this
    omega
  obtain ⟨w, hwl, hw⟩ := gstep (k := C) _ hdep
  set U : Fin e → MvPolynomial σ C := fun i =>
    zh (Fin.castSucc i) - (w (Fin.castSucc i) * (w (Fin.last e))⁻¹) • zh (Fin.last e) with hU
  have hUmk : (fun i : Fin e => Ideal.Quotient.mk J (zh (Fin.castSucc i)) -
      w (Fin.castSucc i) • ((w (Fin.last e))⁻¹ • Ideal.Quotient.mk J (zh (Fin.last e)))) =
      fun i => Ideal.Quotient.mk J (U i) := by
    funext i
    simp only [hU, map_sub, smul_smul]
    rfl
  rw [hUmk] at hw
  refine ⟨e, U, zh (Fin.last e), hdimX, fun j => ?_, hzh1 _, ?_, ?_⟩
  · exact Submodule.sub_mem _ (hzh1 _) (Submodule.smul_mem _ _ (hzh1 _))
  · refine monicOver_of_cover U (hcovJ.trans hw ?_)
    refine Submodule.span_le.mpr ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact one_mem_gen _
    · exact mk_mem_gen_of_mem_span J (hzh1 i)
  · refine hcov.mono_right (Submodule.span_le.mpr ?_)
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact one_mem_gen _
    · have hl : Ideal.Quotient.mk X (zh (Fin.last e)) ∈
          gen (k := C) (Fin.snoc (fun j => Ideal.Quotient.mk X (U j))
            (Ideal.Quotient.mk X (zh (Fin.last e))) : Fin (e + 1) → MvPolynomial σ C ⧸ X) := by
        have := mem_gen (k := C) (Fin.snoc (fun j => Ideal.Quotient.mk X (U j))
          (Ideal.Quotient.mk X (zh (Fin.last e))) : Fin (e + 1) → MvPolynomial σ C ⧸ X)
          (Fin.last e)
        rwa [Fin.snoc_last] at this
      induction j using Fin.lastCases with
      | last => exact hl
      | cast i =>
        have hc := mem_gen (k := C) (Fin.snoc (fun j => Ideal.Quotient.mk X (U j))
          (Ideal.Quotient.mk X (zh (Fin.last e))) : Fin (e + 1) → MvPolynomial σ C ⧸ X)
          (Fin.castSucc i)
        rw [Fin.snoc_castSucc] at hc
        have : Ideal.Quotient.mk X (zh (Fin.castSucc i)) = Ideal.Quotient.mk X (U i) +
            (w (Fin.castSucc i) * (w (Fin.last e))⁻¹) • Ideal.Quotient.mk X (zh (Fin.last e)) := by
          rw [show (w (Fin.castSucc i) * (w (Fin.last e))⁻¹) • Ideal.Quotient.mk X (zh (Fin.last e)) =
            Ideal.Quotient.mk X ((w (Fin.castSucc i) * (w (Fin.last e))⁻¹) • zh (Fin.last e)) from
            (map_smul (Ideal.Quotient.mkₐ C X) _ _).symm, ← map_add]
          simp [hU]
        show Ideal.Quotient.mk X (zh (Fin.castSucc i)) ∈ _
        rw [this]
        exact Submodule.add_mem _ hc (Submodule.smul_mem _ _ hl)

end A192
