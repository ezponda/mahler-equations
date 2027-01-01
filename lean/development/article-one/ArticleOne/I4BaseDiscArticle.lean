import ArticleIFrozen
import ArticleOne.I4BaseCoeffExtension

noncomputable section
namespace I4Base.Disc
open ArticleI

theorem articlePresentation {I : Type} [Fintype I] (f : I → Series)
    (conv : ∀ i, Converges (f i)) :
    ∃ (J : Type) (fin : Fintype J), Nonempty (@Presentation K _ embed rational I f J fin) := by
  apply presentation embed rational _ f conv
  intro F hF
  obtain ⟨n,d,h⟩ := hF
  obtain ⟨n',d',hd,coprime,_⟩ := ArticleI.reduced h
  have dn : d' ≠ 0 := by
    intro z
    exact hd.1 (by rw [z,Polynomial.eval_zero])
  exact ⟨n',d',dn,coprime,hd.2⟩

theorem Presentation.independentOfIndependentAt {I J : Type} [Fintype J]
    {f : I → Series} (B : Presentation embed rational f J)
    {S : Alphabet} {α : K} (hα : InDisc α) (sol : ∀ i, SolutionOn S (f i))
    (arith : IndependentAt S α) :
    letI : Algebra K ℂ := embed.toAlgebra
    AlgebraicIndependent K (fun j => value embed (f (B.a j)) (embed α)) := by
  have h := arith J (f ∘ B.a) (fun j => sol (B.a j)) B.independent
    (fun j => value embed (f (B.a j)) (embed α))
    (fun j => ((converges (sol (B.a j))) _ hα.2).of_norm.hasSum)
  change @AlgebraicIndependent J K ℂ _ _ _ (algebraMap K ℂ).toAlgebra
  rw [toAlgebra_algebraMap]
  exact h

open scoped Polynomial in
theorem Presentation.complexIdeal {I J : Type} [Fintype I] [Fintype J] {f : I → Series}
    (B : Presentation embed rational f J) (ind : Function.Injective (functionEval (f ∘ B.a))) :
    letI : Algebra (Functional.Rat ℂ) (LaurentSeries ℂ) := CoeffExtension.rationalLaurent.toAlgebra
    letI : Algebra K (Functional.Rat ℂ) := (Functional.constMap (K := K) (L := ℂ)).toAlgebra
    RingHom.ker (MvPolynomial.aeval (Functional.formalMap (K := K) (L := ℂ) ∘ f)).toRingHom =
      Ideal.span (Functional.forms B.M ((Functional.regularMap embed : Regular embed →+*
        Functional.Rat ℂ) ∘ B.r)) := by
  have ai : AlgebraicIndependent K[X] (f ∘ B.a) :=
    (algebraicIndependent_iff_injective_aeval).mpr ind
  exact Functional.rationalIdeal (K := K) (L := ℂ) embed B ai

end I4Base.Disc
