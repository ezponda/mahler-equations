import ArticleOne.BConclusion
noncomputable section
namespace I6B
open ArticleI I4Base I4Base.Valuation MvPolynomial
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I] {α : K}
theorem prime_bases (hs : PrimeSet S) : Bases S := by
  refine ⟨fun i => (hs _ i.property).one_lt,?_⟩
  intro i j h
  exact (Nat.coprime_primes (hs _ i.property) (hs _ j.property)).mpr
    (fun e => h (Subtype.ext e))

theorem plain_specializes (hs : PrimeSet S) (P : I → MvPolynomial S K) (ha : InDisc α) :
    Specializes (valuationSeries ∘ P) α := by
  let D := Finset.univ.sup (fun i => (P i).totalDegree)
  let a : I → Weight S 1 1 D := fun i =>
    ⟨by decide,by decide,fun _ _ => P i,fun _ _ => Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)⟩
  have E : valuationSeries ∘ P = series a := by
    funext i; exact (plain_series hs (P i)).symm
  rw [E]
  exact ⟨fun i => (a i).converges,_,valuesAt_spec a ha,
    rank_ideal a (prime_bases hs) (by decide) (by decide) ha _ (valuesAt_spec a ha)⟩

theorem quotient_dimension {F W : Type} [Field F] [AddCommGroup W] [Module F W]
    (P : I → W) (u : W) (hu : u ≠ 0) (U : Submodule F W)
    (E : U = Submodule.span F {u}) :
    Module.finrank F (Submodule.span F (Set.range (U.mkQ ∘ P))) =
    Module.finrank F (Submodule.span F (insert u (Set.range P))) - 1 := by
  let V := Submodule.span F (insert u (Set.range P))
  have : Module.Finite F V := Module.Finite.span_of_finite F ((Set.finite_range P).insert _)
  have sub : U ≤ V := by rw [E]; exact Submodule.span_mono (by simp)
  have ker : Module.finrank F ↥(LinearMap.ker (U.mkQ.comp V.subtype)) = 1 := by
    rw [LinearMap.ker_comp,Submodule.ker_mkQ,← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype,inf_eq_right.mpr sub,E,finrank_span_singleton hu]
  have im : LinearMap.range (U.mkQ.comp V.subtype) =
      Submodule.span F (Set.range (U.mkQ ∘ P)) := by
    rw [LinearMap.range_comp,Submodule.range_subtype]
    have z : U.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
      (by rw [E]; exact Submodule.subset_span (by simp))
    unfold V
    rw [Submodule.map_span,Set.image_insert_eq,z,Set.range_comp,Submodule.span_insert]
    simp
  have h := (U.mkQ.comp V.subtype).finrank_range_add_finrank_ker
  rw [ker,im] at h
  unfold V at h
  omega

theorem weight_rank_formula (P : I → MvPolynomial S K) :
    weightRank P = Module.finrank K (Submodule.span K (insert 1 (Set.range P))) - 1 := by
  apply quotient_dimension P 1 one_ne_zero (constants S)
  ext x
  rw [constants,LinearMap.mem_range,Submodule.mem_span_singleton]
  simp [Algebra.smul_def]

theorem corollary_1_1 (hs : PrimeSet S) (P : I → MvPolynomial S K) (ha : InDisc α) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range
      (fun i => valuationValue (P i) (embed α)))) =
      ((Module.finrank K (Submodule.span K (insert 1 (Set.range P))) - 1 : ℕ) : Cardinal) := by
  rw [← weight_rank_formula]
  exact (valuationRankOfSpecializes hs P (plain_specializes hs P ha)).2

theorem monomials_all (hs : PrimeSet S) (ha : InDisc α)
    (a : I → S →₀ ℕ) (inj : Function.Injective a) (nz : ∀ i, a i ≠ 0) :
    AlgebraicIndependent K (fun i => valuationValue (monomial (a i) (1 : K)) (embed α)) := by
  let P i := monomial (a i) (1 : K)
  obtain ⟨_,y,vals,_,ideal⟩ := plain_specializes hs P ha
  have e : y = fun i => valuationValue (P i) (embed α) := by
    funext i
    rw [valuationValue_eq_germ]
    exact (vals i).tsum_eq.symm
  rw [generatorsTrivial vals (monomialClasses hs a inj nz)] at ideal
  rw [← e]
  exact algebraicIndependent_iff_ker_eq_bot.mpr ideal
end I6B
