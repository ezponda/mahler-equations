import ArticleOne.I4BaseFaceFunctional
import ArticleOne.I4BaseLink
import ArticleOne.I4DescensoPrintedRotClasses
import ArticleOne.I4DescensoLambertBase

noncomputable section
namespace I4Base.PrintedMark
open ArticleI I4Descenso

variable {I : Type} [Fintype I] {f : I → Series}

/-- The printed marked return applied to the original list, with one
scalar equation for each entry, possibly on different alphabets. -/
theorem specializes {K₀ : Type} [Field K₀] [NumberField K₀] (j : K₀ →+* K)
    (α : K₀) (e : ℕ) (mark : Mark.Condition (embed.comp j) α e)
    (sol : ∀ i, ∃ S, SolutionOn S (f i)) : Specializes f (j α) := by
  let y (i : I) := Specialization.value embed (f i) (embed (j α))
  have conv (i : I) : Converges (f i) := by
    obtain ⟨S,hi⟩ := sol i
    exact converges hi
  exact ⟨conv,y,fun i => (conv i _ mark.inside.2).of_norm.hasSum,
    PrintedRotation.markedRankAndIdeal j α e embed mark f sol⟩

private theorem readPoint (b : ℕ) :
    (Rat.castHom K) (Lambert.point (b : ℤ)) = 1 / (b : K) := by
  rw [Lambert.point,map_inv₀,map_intCast,Int.cast_natCast,one_div]

/-- Every positive integer reciprocal with b ≥ 2 has mark exponent one
over ℚ in the prescribed complex inclusion. -/
theorem reciprocalMark {b : ℕ} (hb : 2 ≤ b) :
    Mark.Condition (embed.comp (Rat.castHom K)) (Lambert.point (b : ℤ)) 1 := by
  rw [show embed.comp (Rat.castHom K) = Rat.castHom ℂ from Subsingleton.elim _ _]
  apply Lambert.pointMark
  have h : (2 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb
  rwa [abs_of_nonneg (by positivity : 0 ≤ (b : ℤ))]

theorem specializesReciprocal {b : ℕ} (hb : 2 ≤ b)
    (sol : ∀ i, ∃ S, SolutionOn S (f i)) : Specializes f (1 / (b : K)) := by
  rw [← readPoint b]
  exact specializes (Rat.castHom K) _ 1 (reciprocalMark hb) sol

theorem varyingReciprocal {b : ℕ} (hb : 2 ≤ b) (f : I → Series)
    (sol : ∀ i, ∃ S, SolutionOn S (f i)) : Conclusion f (1 / (b : K)) := by
  obtain ⟨S,hs,hsf⟩ := commonAlphabet f sol
  exact ⟨specializesReciprocal hb sol,PrintedFace.functionalDegree hs hsf⟩

theorem second : A2 :=
  fun S hs _ hb _ _ _ sol =>
    ⟨specializesReciprocal hb (fun i => ⟨S,sol i⟩),PrintedFace.functionalDegree hs sol⟩

end I4Base.PrintedMark
