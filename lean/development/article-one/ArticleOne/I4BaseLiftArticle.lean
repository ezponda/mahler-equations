import ArticleOne.I4BaseArticleR4

noncomputable section
namespace I4Base
open ArticleI MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {f : I → Series}

def Disc.Presentation.LiftsAt (B : Disc.Presentation embed rational f J)
    (α : K) (hα : InDisc α) : Prop :=
  ∀ (P : MvPolynomial I K), P ≠ 0 →
    eval₂Hom embed (fun i => Disc.value embed (f i) (embed α)) P = 0 →
    let Q : MvPolynomial I (Disc.Regular embed) := aeval (fun i => X i +
      C (algebraMap K (Disc.Regular embed) (Disc.point embed α hα.2 (B.r i)) - B.r i)) P
    MvPolynomial.map (Disc.point embed α hα.2).toRingHom Q = P ∧
    Q.totalDegree = P.totalDegree ∧
    homogeneousComponent P.totalDegree Q = MvPolynomial.map (algebraMap K (Disc.Regular embed))
      (homogeneousComponent P.totalDegree P) ∧
    eval₂Hom (Disc.series embed).toRingHom f Q = 0

omit [Fintype I] in
/-- Only the specialization of the selected basis sublist is needed. -/
theorem Disc.Presentation.liftsAt (B : Disc.Presentation embed rational f J) {α : K}
    (hα : InDisc α) (special : Specializes (f ∘ B.a) α) : B.LiftsAt α hα := by
  obtain ⟨_,y,vals,_,ideal⟩ := special
  have iy : AlgebraicIndependent K y := by
    rw [generatorsTrivial vals B.independent] at ideal
    exact algebraicIndependent_iff_ker_eq_bot.mpr ideal
  have ey : y = fun j => Disc.value embed (f (B.a j)) (embed α) := by
    funext j
    exact (vals j).tsum_eq.symm
  have indep : letI : Algebra K ℂ := embed.toAlgebra; AlgebraicIndependent K
      (fun j => Disc.value embed (f (B.a j)) (embed α)) := by
    change @AlgebraicIndependent J K ℂ _ _ _ (algebraMap K ℂ).toAlgebra
    rw [toAlgebra_algebraMap,← ey]
    exact iy
  intro P _ rel
  exact Disc.Presentation.lift embed B α hα.2 indep P rel

/-- The basis and remainders can be chosen for the whole family before any point
or specialization theorem is selected. -/
theorem uniformLifting (f : I → Series) (conv : ∀ i, Converges (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ α (hα : InDisc α), Specializes (f ∘ B.a) α → B.LiftsAt α hα := by
  obtain ⟨J,inst,⟨B⟩⟩ := Disc.articlePresentation f conv
  exact ⟨J,inst,B,fun _ ha => B.liftsAt ha⟩

theorem uniformLiftingOfOpening (opening : OpeningTheorem)
    (f : I → Series) (hf : ∀ i, ∃ S, SolutionOn S (f i)) :
    ∃ (J : Type) (fin : Fintype J) (B : @Disc.Presentation K _ embed rational I f J fin),
      ∀ α (hα : InDisc α),
        ((∃ S, PrimeSet S ∧ S.card ≤ 2 ∧ ∀ i, SolutionOn S (f i)) ∨
          (∃ b : ℕ, 2 ≤ b ∧ α = 1 / (b : K)) ∨
          (∀ i, ∃ S, PolynomialSolution S (f i))) → B.LiftsAt α hα := by
  have conv (i : I) : Converges (f i) := by
    obtain ⟨S,sol⟩ := hf i
    exact converges sol
  obtain ⟨J,inst,B,h⟩ := uniformLifting f conv
  refine ⟨J,inst,B,fun α hα casesA => h α hα ?_⟩
  apply (opening J (f ∘ B.a) α hα (fun j => hf (B.a j)) _).1
  rcases casesA with ⟨S,hs,sz,which⟩ | rationalPoint | poly
  · exact Or.inl ⟨S,hs,sz,fun j => which (B.a j)⟩
  · exact Or.inr (Or.inl rationalPoint)
  · exact Or.inr (Or.inr fun j => poly (B.a j))

end I4Base
