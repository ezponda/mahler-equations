import RayCertifiedCocycles

/-! Pullback of relations through the actual monomial action.
The coefficient homomorphism can be a regular evaluation, a
translated fraction-field map, or a map to analytic germs. -/
namespace ArticleI.Manuscript

open MvPolynomial

set_option autoImplicit false

theorem rayMonomialRelation_pullback {S W : Type} [Fintype S] [AddCommMonoid W]
    (w : S → W) (d : W) {A : Type} [CommRing A]
    [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)] :
    let G := RayGradeMonomials w d
    ∃ pull : MvPolynomial (G × G) A →ₐ[A] MvPolynomial (S × S) A,
      ∀ {L : Type} [CommRing L] (e : A →+* L)
        (B : Matrix S S L) (weight : RayWeightPreserving w B) (P : MvPolynomial (G × G) A),
        eval₂Hom e (fun uv => B uv.1 uv.2) (pull P) =
          eval₂Hom e (fun uv => rayMonomialMatrix w d B weight uv.1 uv.2) P := by
  dsimp only
  classical
  choose Q _ entries using fun u v => rayMonomialMatrix_entryPolynomial w d u v
  let G := RayGradeMonomials w d
  let F (uv : G × G) := MvPolynomial.map (Int.castRingHom A) (Q uv.1 uv.2)
  let pull : MvPolynomial (G × G) A →ₐ[A] MvPolynomial (S × S) A := aeval F
  refine ⟨pull, ?_⟩
  intro L _ e B weight P
  have cmp : (eval₂Hom e (fun uv : S × S => B uv.1 uv.2)).comp pull.toRingHom =
      eval₂Hom e (fun uv : G × G => rayMonomialMatrix w d B weight uv.1 uv.2) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [pull, RingHom.comp_apply]
    · intro uv
      simp only [pull, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_X, eval₂Hom_X']
      change eval₂ e (fun ij : S × S => B ij.1 ij.2) (F uv) = _
      change eval₂ e (fun ij : S × S => B ij.1 ij.2)
        (MvPolynomial.map (Int.castRingHom A) (Q uv.1 uv.2)) = _
      rw [eval₂_map]
      have cast : e.comp (Int.castRingHom A) = Int.castRingHom L := by
        ext n
        simp
      rw [cast]
      exact (entries uv.1 uv.2 B weight).symm
  exact DFunLike.congr_fun cmp P

/-- On every subset of the orbit, the ideal of evaluated monomial
relations is the comap of the raw matrix relation ideal. Stability
therefore passes to the monomial representation on the same set. -/
theorem rayMonomialOrbitIdeal_pullback {S W : Type} [Fintype S] [AddCommMonoid W]
    (w : S → W) (d : W) {A : Type} [CommRing A]
    [Fintype (RayGradeMonomials w d)] [DecidableEq (RayGradeMonomials w d)] :
    let G := RayGradeMonomials w d
    ∃ pull : MvPolynomial (G × G) A →ₐ[A] MvPolynomial (S × S) A,
      (∀ {L : Type} [CommRing L] (e : A →+* L)
        (B : Matrix S S L) (weight : RayWeightPreserving w B) (P : MvPolynomial (G × G) A),
        eval₂Hom e (fun uv => B uv.1 uv.2) (pull P) =
          eval₂Hom e (fun uv => rayMonomialMatrix w d B weight uv.1 uv.2) P) ∧
      ∀ (ev : ℕ → A →+* ℂ) (B : ℕ → Matrix S S ℂ)
        (weight : ∀ t, RayWeightPreserving w (B t)) (Z : Set ℕ),
        orbitRelationIdeal ev (fun t uv => rayMonomialMatrix w d (B t) (weight t) uv.1 uv.2) Z =
          (orbitRelationIdeal ev (fun t uv => B t uv.1 uv.2) Z).comap pull.toRingHom := by
  obtain ⟨pull, eval⟩ := rayMonomialRelation_pullback (A := A) w d
  refine ⟨pull, eval, ?_⟩
  intro ev B weight Z
  ext P
  rw [Ideal.mem_comap, mem_orbitRelationIdeal, mem_orbitRelationIdeal]
  constructor <;> intro h t ht
  · exact (eval (ev t) (B t) (weight t) P).trans (h t ht)
  · exact (eval (ev t) (B t) (weight t) P).symm.trans (h t ht)

end ArticleI.Manuscript
