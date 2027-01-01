import ArticleOne.BSample
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {I X : Type} [Fintype I]

theorem square_minor (f : I → X → K) (li : LinearIndependent K f) :
    ∃ r : I → X, IsUnit (Matrix.of fun i j => f j (r i)).det := by
  let g : X → I → K := fun x i => f i x
  have E : Submodule.span K (Set.range g) = ⊤ := by
    apply Submodule.dualAnnihilator_eq_bot_iff.mp
    apply eq_bot_iff.mpr
    intro L hL
    let c := fun i => L (Pi.single i 1)
    have H (v : I → K) : L v = ∑ i, c i * v i := by
      have W : v = ∑ i, v i • (Pi.single i 1 : I → K) := by
        funext i; simp [Pi.single_apply]
      conv => lhs; rw [W,map_sum]
      simp [c,mul_comm]
    have z : ∑ i, c i • f i = 0 := by
      funext x
      have Z : L (g x) = 0 := (Submodule.mem_dualAnnihilator _).mp hL _ (Submodule.subset_span (Set.mem_range_self x))
      rw [H] at Z
      simpa [g] using Z
    have hc := Fintype.linearIndependent_iff.mp li c z
    change L = 0
    ext v
    simp [H,hc]
  obtain ⟨J,a,inj,span,ind⟩ := exists_linearIndependent' K g
  have fin : Finite J := ind.finite
  let _ := Fintype.ofFinite J
  have card : Fintype.card J = Fintype.card I := by
    rw [← finrank_span_eq_card ind,span,E,finrank_top,Module.finrank_pi]
  let e := Fintype.equivOfCardEq card.symm
  refine ⟨a ∘ e,(Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp ?_)⟩
  exact ind.comp e e.injective
end I6B
