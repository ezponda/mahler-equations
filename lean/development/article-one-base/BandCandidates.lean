import BandSeparation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Choose coordinates of actual band rows, with all prescribed centres
excluded and with a fixed number of rows for the slot. -/
namespace ArticleI.Manuscript
open Finset MvPowerSeries
open scoped Classical

/-- An alphabet and a regular family independent modulo rays have a
basis of actual coefficient rows at each sufficiently large scale.
Any set of at most `J` centres can be excluded. -/
theorem bandChooseCandidateBasis (S : Alphabet) (hs : PrimeSet S) {I : Type} [Fintype I]
    (B : I → RowRing S) (regular : ∀ i, RegularOperator S (B i))
    (indep : LinearIndependent K ((rayOperators S).mkQ ∘ B)) (J : ℕ) :
    ∃ (C η L₀ : ℝ), 1 < C ∧ 0 < η ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, ∀ centres : Finset (S → ℝ), centres.card ≤ J →
        ∃ a : Fin (Fintype.card I) → (S →₀ ℕ),
          (∀ j, L ≤ (index S (a j) : ℝ) ∧ (index S (a j) : ℝ) ≤ C*L ∧
            ∀ c ∈ centres, η ≤ ‖(fun p : S => (a j p : ℝ)/Real.log L) - c‖) ∧
          LinearIndependent K (fun j i => coeff (a j) (B i)) ∧
          Submodule.span K (Set.range (fun j i => coeff (a j) (B i))) = ⊤ := by
  classical
  obtain ⟨C,η,L₀,hC,hη,hL,rank⟩ := bandRank
    S hs I B regular indep J
  refine ⟨C,η,L₀,hC,hη,hL,fun L h centres count => ?_⟩
  let slot : centres → Fin J := Fin.castLE count ∘ (equivFinOfCardEq (rfl : centres.card = centres.card))
  have si : Function.Injective slot := (Fin.castLE_injective count).comp (Equiv.injective _)
  let chosen (j : Fin J) := Function.extend slot (fun c : centres => c.val) (fun _ => 0) j
  have incl (c : centres) : chosen (slot c) = c.val := si.extend_apply _ _ c
  let valid (a : S →₀ ℕ) := L ≤ (index S a : ℝ) ∧ (index S a : ℝ) ≤ C*L ∧
        ∀ j, η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - chosen j‖
  let row (a : S →₀ ℕ) (i : I) := coeff a (B i)
  let vectors : Set (I → K) := {v | ∃ a, valid a ∧ v = row a}
  have full : Submodule.span K vectors = ⊤ := by
    simpa only [vectors,valid,row,and_assoc] using rank L h chosen
  have card : Module.finrank K (Submodule.span K vectors) = Fintype.card I := by
    rw [full,finrank_top,Module.finrank_pi_fintype]
    simp
  obtain ⟨f,member,span,li⟩ := Submodule.exists_fun_fin_finrank_span_eq K vectors
  let z : Fin (Fintype.card I) → (I → K) := f ∘ Fin.cast card.symm
  have candidates (j : Fin (Fintype.card I)) : ∃ a, valid a ∧ z j = row a := member _
  choose a bounds read using candidates
  have relation : z = fun j => row (a j) := funext read
  refine ⟨a,?_,?_,?_⟩
  · intro j
    refine ⟨(bounds j).1,(bounds j).2.1,fun c hc => ?_⟩
    simpa only [incl ⟨c,hc⟩] using (bounds j).2.2 (slot ⟨c,hc⟩)
  · change LinearIndependent K (fun j => row (a j))
    rw [← relation]
    exact li.comp _ (Fin.cast_injective _)
  · change Submodule.span K (Set.range (fun j => row (a j))) = ⊤
    rw [← relation]
    change Submodule.span K (Set.range (f ∘ Fin.cast card.symm)) = ⊤
    have surj : Function.Surjective (Fin.cast card.symm) := (finCongr card.symm).surjective
    rw [surj.range_comp,span,full]

end ArticleI.Manuscript
