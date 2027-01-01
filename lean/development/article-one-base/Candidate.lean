import All
import PrimitiveReduction
import RaySplit

/-! Integrated endpoints and the normalized auxiliary family, prior to
any choice of a mixed test or of a place. -/
noncomputable section
namespace ArticleI
open Submodule

theorem primitiveSublist {S : Alphabet} (hs : PrimeSet S) {I : Type} [Fintype I] {f : I → Series}
    (sol : ∀ i, SolutionOn S (f i)) :
    ∃ (D : MvPolynomial S ℚ) (J : Type) (_ : Fintype J) (g : J → Series),
      MvPolynomial.constantCoeff (rationalOp D) = 1 ∧
      (∀ j, atomSolution D (g j) ∧ SolutionOn S (g j) ∧ rationalCoefficients (g j)) ∧
      LinearIndependent K (cl ∘ g) ∧
      ∀ i, cl (f i) ∈ span K (Set.range (cl ∘ g)) := by
  obtain ⟨U,fin,u,h,r,_,m⟩ := rationalSublist hs sol
  obtain ⟨D,J,inst,g,unit,hg,li,z⟩ := atomSublist hs h r
  refine ⟨D,J,inst,g,unit,fun j => ⟨hg j,atomSolutionData hs unit (hg j)⟩,li,fun i => ?_⟩
  refine (show span K (Set.range (cl ∘ u)) ≤ span K (Set.range (cl ∘ g)) from ?_) (m i)
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact z j

theorem reciprocalOfAtoms (ray : rayInput) (build : atomConstruction) : Reciprocal :=
  reciprocalOfWindows ray (windowsOfAtoms build)

theorem theoremAOfAtoms (ray : rayInput) (build : atomConstruction) : TheoremA :=
  ⟨prescribed,reciprocalOfAtoms ray build⟩

theorem reciprocalOfSeparation (ray : rayInput) (samples : separatedSamples) : Reciprocal :=
  reciprocalSeparated prescribed ray samples

theorem theoremAOfSeparation (ray : rayInput) (samples : separatedSamples) : TheoremA :=
  ⟨prescribed,reciprocalOfSeparation ray samples⟩
end ArticleI
