import AppendixA.HilbertLower.Count
import AppendixA.HilbertLower.Interp

/-!
# Lemma A.5, lower bound (mult.tex 234–240, proof 269–354; in the form used here)

`A152.HilbertLowerStatement` as locked in run 152. The route differs from the printed one in one point: no
separability of the generic fibre is used. Any linear Noether normalization (`A173.noether`) works; the
Bezoutian of `n` combinations of the equations interpolates the whole local algebra at each isolated zero
over `F = \overline{C(t)}` (`A186.interp`), with the bound `n(b−1)` in place of the printed `r(b−1)`.
-/

namespace A186

open MvPolynomial A152 A158 A160 A163 A167 A173 Filter
open OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

noncomputable section

universe u v

lemma totalDegree_map_le' {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : Type*} (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

/-- `A186.interp` with variables indexed by any finite type. -/
theorem interp_sigma {F : Type*} [Field F] [IsAlgClosed F] {σ : Type*} [Fintype σ]
    (P : Fin (Fintype.card σ) → MvPolynomial σ F) {b : ℕ} (hP : ∀ i, (P i).totalDegree ≤ b)
    (I : Ideal (MvPolynomial σ F)) (hPI : Ideal.span (Set.range P) ≤ I)
    (hiso : ∀ a : σ → F, (∀ f ∈ I, eval a f = 0) →
      ∃ s : MvPolynomial σ F, eval a s ≠ 0 ∧ ∃ N, 1 ≤ N ∧
        ∀ i : σ, s * (X i - C (a i)) ^ N ∈ Ideal.span (Set.range P))
    (f : MvPolynomial σ F) :
    ∃ g : MvPolynomial σ F, g.totalDegree ≤ Fintype.card σ * (b - 1) ∧ f - g ∈ I := by
  classical
  set eqv := Fintype.equivFin σ
  set φ : MvPolynomial σ F →+* MvPolynomial (Fin (Fintype.card σ)) F :=
    (rename eqv : _ →ₐ[F] _).toRingHom with hφ
  set ψ : MvPolynomial (Fin (Fintype.card σ)) F →+* MvPolynomial σ F :=
    (rename eqv.symm : _ →ₐ[F] _).toRingHom with hψ
  have hψφ : ψ.comp φ = RingHom.id _ := by
    ext x
    · simp [hφ, hψ]
    · simp [hφ, hψ, rename_X]
  have hrw : ∀ p, φ p = rename eqv p := fun _ => rfl
  set P' : Fin (Fintype.card σ) → MvPolynomial (Fin (Fintype.card σ)) F := fun i => φ (P i)
    with hP'
  have hspan : Ideal.span (Set.range P') = (Ideal.span (Set.range P)).map φ := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨g', hg', hfg'⟩ := interp P' (b := b) (fun i => by
      show (rename eqv (P i)).totalDegree ≤ b
      exact (totalDegree_rename_le _ _).trans (hP i))
    (I.map φ) (hspan ▸ Ideal.map_mono hPI) (fun a' ha' => by
      obtain ⟨s, hs, N, hN, hsN⟩ := hiso (a' ∘ eqv) (fun f hf => by
        rw [← eval_rename]
        exact ha' _ (Ideal.mem_map_of_mem φ hf))
      refine ⟨φ s, by rw [hrw, eval_rename]; exact hs, N, hN, fun i' => ?_⟩
      have := Ideal.mem_map_of_mem φ (hsN (eqv.symm i'))
      rw [← hspan] at this
      convert this using 1
      rw [map_mul, map_pow, map_sub, hrw (X _), rename_X, Equiv.apply_symm_apply]
      congr 3
      rw [hrw, rename_C, Function.comp_apply, Equiv.apply_symm_apply]) (φ f)
  refine ⟨ψ g', (totalDegree_rename_le _ _).trans hg', ?_⟩
  have := Ideal.mem_map_of_mem ψ hfg'
  rw [Ideal.map_map, hψφ, Ideal.map_id, map_sub, ← RingHom.comp_apply, hψφ,
    RingHom.id_apply] at this
  exact this

section Top

variable {C : Type u} [Field C] {σ : Type v} [Fintype σ]

lemma hilb_top (m : ℕ) : hilb (⊤ : Ideal (MvPolynomial σ C)) m = 0 := by
  have : Subsingleton (MvPolynomial σ C ⧸ (⊤ : Ideal (MvPolynomial σ C))) :=
    Ideal.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

lemma deg_top : deg (⊤ : Ideal (MvPolynomial σ C)) = 0 := by
  have hp : IsHilbPoly (⊤ : Ideal (MvPolynomial σ C)) 0 := Eventually.of_forall fun m => by
    rw [Polynomial.eval_zero, hilb_top, Nat.cast_zero]
  rw [deg_eq hp, projectiveDegree, Polynomial.leadingCoeff_zero]
  simp

end Top

lemma eval₂_X_eq {R A : Type*} [CommRing R] [CommRing A] {σ : Type*} (φ : A →+* MvPolynomial σ R)
    (p : MvPolynomial σ A) :
    eval₂ φ X p = ∑ α ∈ p.support, φ (AddMonoidAlgebra.coeff p α) * monomial α 1 := by
  conv_lhs => rw [p.as_sum]
  rw [eval₂_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]

/-- **Lemma A.5, lower bound** (mult.tex 234–240), as locked in run 152. -/
theorem hilbertLower (C : Type u) [Field C] (σ : Type v) [Fintype σ] [IsAlgClosed C] :
    HilbertLowerStatement C σ := by
  classical
  intro Fs b d S hb hFs hS hdim m hm
  set n := Fintype.card σ with hn
  set I := S.inf id with hI
  rcases S.eq_empty_or_nonempty with hSe | hne
  · have hItop : I = ⊤ := by rw [hI, hSe, Finset.inf_empty]
    rw [hItop, deg_top, zero_mul]
    positivity
  have hSp : ∀ p ∈ S, p.IsPrime := fun p hp => (hS hp).1.1
  have hItop : I ≠ ⊤ := by
    obtain ⟨p, hp⟩ := hne
    exact fun h => (hSp p hp).ne_top (top_le_iff.mp (h ▸ Finset.inf_le (f := id) hp))
  have : Nontrivial (MvPolynomial σ C ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  set y := coord I with hy
  obtain ⟨e, z, hz, hzs, G, hG⟩ := A173.noether (k := C) y
  -- linear lifts of `z`
  have hlift : ∀ j, ∃ w : MvPolynomial σ C, w.totalDegree ≤ 1 ∧ Ideal.Quotient.mk I w = z j := by
    intro j
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C).mp (hzs j)
    refine ⟨∑ i, c i • X i, ?_, ?_⟩
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      exact (totalDegree_smul_le _ _).trans (totalDegree_X i).le
    · show Ideal.Quotient.mkₐ C I (∑ i, c i • X i) = z j
      rw [map_sum, ← hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      rfl
  choose zh hzh1 hzh using hlift
  have hzeq : z = fun j => Ideal.Quotient.mk I (zh j) := funext fun j => (hzh j).symm
  subst hzeq
  have hmkz : ∀ h : MvPolynomial (Fin e) C,
      aeval (fun j => Ideal.Quotient.mk I (zh j)) h = Ideal.Quotient.mk I (aeval zh h) := by
    intro h
    have := congrArg (fun φ => φ h) (MvPolynomial.comp_aeval (R := C) zh (Ideal.Quotient.mkₐ C I))
    simpa using this.symm
  have hyall : ∀ a : MvPolynomial σ C ⧸ I, ∃ m, a ∈ productsLe C y m := fun a => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨_, mem_productsLe_coord I r⟩
  have hint := isIntegral_cover y hyall _ G hG
  obtain ⟨hed, hind⟩ := dims hSp hne hdim zh hz hint
  subst hed
  -- the field `F = \overline{Frac C[t]}`
  let K := FractionRing (MvPolynomial (Fin e) C)
  let F := AlgebraicClosure K
  set ι : MvPolynomial (Fin e) C →+* F :=
    (algebraMap K F).comp (algebraMap (MvPolynomial (Fin e) C) K) with hι
  have hιinj : Function.Injective ι :=
    (algebraMap K F).injective.comp (IsFractionRing.injective (MvPolynomial (Fin e) C) K)
  set IF := Ideal.span (rho ι '' (I : Set (MvPolynomial σ C)) ∪ Set.range (ell ι zh)) with hIF
  have hFsI : ∀ f ∈ Fs, f ∈ I := fun f hf => by
    rw [hI, Submodule.mem_finsetInf]
    exact fun p hp => (hS hp).1.2 (Ideal.subset_span hf)
  -- the generators of `J'_F`
  set T : Finset (MvPolynomial σ F) := Fs.image (rho ι) ∪ Finset.univ.image (ell ι zh) with hT
  set g : Fin T.card → MvPolynomial σ F := fun i => (T.equivFin.symm i : MvPolynomial σ F) with hg
  have hrange : Set.range g = rho ι '' (Fs : Set (MvPolynomial σ C)) ∪ Set.range (ell ι zh) := by
    have h1 : Set.range g = (T : Set (MvPolynomial σ F)) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (T.equivFin.symm i).2
      · intro hx
        exact ⟨T.equivFin ⟨x, hx⟩, by simp [hg]⟩
    rw [h1, hT, Finset.coe_union, Finset.coe_image, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
  have hgT : ∀ j, g j ∈ rho ι '' (Fs : Set (MvPolynomial σ C)) ∪ Set.range (ell ι zh) :=
    fun j => hrange ▸ Set.mem_range_self j
  have hgI : ∀ j, g j ∈ IF := by
    intro j
    rcases hgT j with ⟨f, hf, hfe⟩ | hj
    · rw [← hfe]
      exact Ideal.subset_span (Or.inl ⟨f, hFsI f hf, rfl⟩)
    · exact Ideal.subset_span (Or.inr hj)
  have hmin : ∀ a : σ → F, (∀ f ∈ IF, eval a f = 0) →
      RingHom.ker (eval a : MvPolynomial σ F →+* F) ∈ (Ideal.span (Set.range g)).minimalPrimes := by
    intro a ha
    rw [hrange]
    refine isolated hιinj Fs hS zh hint hind a
      (fun f hf => ha _ (Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩))) fun j => ?_
    have := ha _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
    rw [ell, map_sub, eval_C, sub_eq_zero] at this
    exact this
  obtain ⟨P, hPg, hiso⟩ := exists_iso g IF hgI hmin
  have hPdeg : ∀ i, (P i).totalDegree ≤ b := by
    have hgdeg : ∀ j, g j ∈ restrictTotalDegree σ F b := by
      intro j
      rw [mem_restrictTotalDegree]
      rcases hgT j with ⟨f, hf, hfe⟩ | ⟨i, hi⟩
      · rw [← hfe]
        exact (totalDegree_map_le' _ f).trans (hFs f hf)
      · rw [← hi]
        refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact ((totalDegree_map_le' _ _).trans (hzh1 i)).trans hb
        · rw [totalDegree_C]
          exact Nat.zero_le _
    have hle : Submodule.span F (Set.range g) ≤ restrictTotalDegree σ F b :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hgdeg)
    exact fun i => (mem_restrictTotalDegree _ _ _).mp (hle (hPg i))
  have hPI : Ideal.span (Set.range P) ≤ IF := by
    have hle : Submodule.span F (Set.range g) ≤ IF.restrictScalars F :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hgI)
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hle (hPg i)
  have hinterp := interp_sigma P hPdeg IF hPI hiso
  -- descent for the cover `G`
  choose lift hlift using fun a : MvPolynomial σ C ⧸ I => Ideal.Quotient.mk_surjective a
  have hdesc : ∀ g₀ ∈ G, ∃ D : MvPolynomial (Fin e) C, D ≠ 0 ∧
      ∃ g' : MvPolynomial σ (MvPolynomial (Fin e) C), g'.totalDegree ≤ n * (b - 1) ∧
        aeval zh D * lift g₀ -
          eval₂ (aeval zh : MvPolynomial (Fin e) C →ₐ[C] _).toRingHom X g' ∈ I :=
    fun g₀ _ => descent (K := K) (F := F) zh I (lift g₀) (hinterp (rho ι (lift g₀)))
  choose! D hD g' hg' hDg using hdesc
  set M : Finset (σ →₀ ℕ) := G.biUnion fun g₀ => (g' g₀).support with hM
  set bM : (σ →₀ ℕ) → MvPolynomial σ C ⧸ I := fun α => Ideal.Quotient.mk I (monomial α 1) with hbM
  have hMdeg : ∀ α ∈ M, bM α ∈ productsLe C y (n * (b - 1)) := by
    intro α hα
    obtain ⟨g₀, hg₀, hαg⟩ := Finset.mem_biUnion.mp hα
    have h1 := mem_productsLe_coord I (monomial α (1 : C))
    rw [totalDegree_monomial α one_ne_zero] at h1
    exact productsLe_mono y ((le_totalDegree hαg).trans (hg' g₀ hg₀)) h1
  have hGM : ∀ g₀ ∈ G, ∃ D : MvPolynomial (Fin e) C, D ≠ 0 ∧
      ∃ q : (σ →₀ ℕ) → MvPolynomial (Fin e) C,
        aeval (fun j => Ideal.Quotient.mk I (zh j)) D * g₀ =
          ∑ α ∈ M, aeval (fun j => Ideal.Quotient.mk I (zh j)) (q α) * bM α := by
    intro g₀ hg₀
    refine ⟨D g₀, hD g₀ hg₀, fun α => AddMonoidAlgebra.coeff (g' g₀) α, ?_⟩
    have h1 := hDg g₀ hg₀
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_mul, hlift, ← hmkz,
      eval₂_X_eq, map_sum] at h1
    rw [h1]
    have hsub : (g' g₀).support ⊆ M := fun α hα => Finset.mem_biUnion.mpr ⟨g₀, hg₀, hα⟩
    refine Finset.sum_subset hsub (fun α _ hα => ?_) |>.trans ?_
    · rw [notMem_support_iff] at hα
      rw [hα, map_zero, zero_mul, map_zero]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, hmkz]
      rfl
  have hnzd : ∀ h : MvPolynomial (Fin e) C, h ≠ 0 → ∀ a : MvPolynomial σ C ⧸ I,
      aeval (fun j => Ideal.Quotient.mk I (zh j)) h * a = 0 → a = 0 := by
    intro h hh a ha
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hmkz, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at ha
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact nzd_of_dims hSp zh hind hh r ha
  obtain ⟨S', hdeg, hlow⟩ := base_lower I hItop _ hzs G hG hnzd M bM hMdeg hGM
  -- the inequality
  set c := n * (b - 1) with hc
  have hcm : c ≤ m := le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hm
  have hk : m - c + c = m := Nat.sub_add_cancel hcm
  calc deg I * ((m - n * b + e).choose e : ℚ)
      ≤ (S'.card : ℚ) * ((m - n * b + e).choose e : ℚ) :=
        mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg _)
    _ ≤ ((S'.card * (m - c + e).choose e : ℕ) : ℚ) := by
        push_cast
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact_mod_cast Nat.choose_le_choose _ (by
          have : c ≤ n * b := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
          omega)
    _ ≤ (hilb I m : ℚ) := by
        rw [hilb_eq]
        have := hlow (m - c)
        rw [hk] at this
        exact_mod_cast this

end

end A186
