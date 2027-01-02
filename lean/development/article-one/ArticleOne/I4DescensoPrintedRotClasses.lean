import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoRotationAction
import ArticleOne.I4DescensoMarkedEndpoint
import ArticleOne.I4DescensoPlaceRank

namespace I4Descenso.PrintedRotation
open ArticleI NumberField PowerSeries
open scoped Classical
noncomputable section

theorem operatorStability {f : Series} (mem : f ∈ operatorSeries) {a : K}
    {e : ℕ} (ep : 0 < e) (root : a^e = 1) : rescale a f ∈ operatorSeries := by
  obtain ⟨S,sol⟩ := mem
  obtain ⟨T,_,out⟩ := solutionRescale sol ep root
  exact ⟨T,out⟩

theorem rootNotZero {a : K} {e : ℕ} (ep : 0 < e) (root : a^e = 1) : a ≠ 0 := by
  intro z
  rw [z,zero_pow ep.ne'] at root
  exact zero_ne_one root

theorem classSpaceStable {a : K} {e : ℕ} (ep : 0 < e) (root : a^e = 1)
    {x : Rotation.Classes K} (mem : x ∈ operatorClassSpace) :
    Rotation.rescaleClass a x ∈ operatorClassSpace := by
  obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp mem
  exact Submodule.mem_map.mpr ⟨rescale a f,operatorStability hf ep root,
    (Rotation.rescaleClass_apply a f).symm⟩

/-- Rotation on the actual operator class space, obtained from the
periodic masks and exceptional sections. -/
def rotclasses {a : K} {e : ℕ} (ep : 0 < e) (root : a^e = 1) :
    operatorClassSpace ≃ₗ[K] operatorClassSpace where
  toFun x := ⟨Rotation.rescaleClass a x.val,classSpaceStable ep root x.property⟩
  invFun x := ⟨Rotation.rescaleClass a⁻¹ x.val,
    classSpaceStable ep (by rw [inv_pow,root,inv_one]) x.property⟩
  left_inv x := Subtype.ext (Rotation.rescaleClass_leftInverse a (rootNotZero ep root) x.val)
  right_inv x := Subtype.ext (by
    simpa only [inv_inv] using
      Rotation.rescaleClass_leftInverse a⁻¹ (inv_ne_zero (rootNotZero ep root)) x.val)
  map_add' x y := Subtype.ext ((Rotation.rescaleClass a).map_add x.val y.val)
  map_smul' c x := Subtype.ext ((Rotation.rescaleClass a).map_smul c x.val)

theorem rotclasses_apply {a : K} {e : ℕ} (ep : 0 < e) (root : a^e = 1)
    (f : Series) (hf : f ∈ operatorSeries) :
    (rotclasses ep root ⟨Rotation.cl f,Submodule.mem_map.mpr ⟨f,hf,rfl⟩⟩).val =
      Rotation.cl (rescale a f) :=
  Rotation.rescaleClass_apply a f

theorem rotationPreservesRank {I : Type} (f : I → Series) {a : K} (nz : a ≠ 0) :
    classRank (fun i => rescale a (f i)) = classRank f := by
  let R := Rotation.rescaleClassEquiv a nz
  let V := Submodule.span K (Set.range (Rotation.cl ∘ f))
  let W := Submodule.span K (Set.range (Rotation.cl ∘ fun i => rescale a (f i)))
  have eq : V.map R.toLinearMap = W := by
    unfold V W
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  change Module.finrank K W = Module.finrank K V
  rw [← eq,LinearEquiv.finrank_map_eq]

theorem markedTransport {K₀ I : Type} [Field K₀] [NumberField K₀]
    (j : K₀ →+* K) (α : K₀) (e : ℕ) (ι σ : K →+* ℂ)
    (mark : Mark.Condition (ι.comp j) α e) (contract : ‖σ (j α)‖ < 1)
    (source : Rotation.IndependenceFor (I := I) operatorSeries σ (σ (j α))) :
    Rotation.IndependenceFor (I := I) operatorSeries ι (ι (j α)) := by
  let _ : IsAlgClosed K := (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  exact Rotation.markedTransport j α e ι σ mark contract operatorSeries
    (fun τ _ hg => mapOperatorSeries τ hg)
    (fun a root _ hg => operatorStability hg mark.exponent_pos root) source

theorem independenceAtMarked [ExternalInput.Evertse] {K₀ : Type} [Field K₀] [NumberField K₀]
    (j : K₀ →+* K) (α : K₀) (e : ℕ) (ι : K →+* ℂ)
    (mark : Mark.Condition (ι.comp j) α e) (I : Type) [Fintype I] :
    Rotation.IndependenceFor (I := I) operatorSeries ι (ι (j α)) := by
  choose σ restr using fun v : InfinitePlace K₀ => extendComplexEmbedding j v.embedding
  obtain ⟨v,hv,common⟩ := commonMarkedPlace j α e ι mark σ restr auxiliarySupply
  have read : σ v (j α) = v.embedding α := DFunLike.congr_fun (restr v) α
  apply markedTransport j α e ι (σ v) mark _ (common I)
  rwa [read,InfinitePlace.norm_embedding_eq]

/-- Rank and the affine relation ideal at the prescribed marked embedding,
using the printed route for the rotation step. -/
theorem markedRankAndIdeal [ExternalInput.Evertse] {K₀ I : Type} [Field K₀] [NumberField K₀] [Fintype I]
    (j : K₀ →+* K) (α : K₀) (e : ℕ) (ι : K →+* ℂ)
    (mark : Mark.Condition (ι.comp j) α e) (f : I → Series) (mem : ∀ i, f i ∈ operatorSeries) :
    Specialization.RankAndIdeal ι f (j α) (fun i => Specialization.value ι (f i) (ι (j α))) := by
  apply Specialization.rankAndIdeal ι f mem (j α) mark.inside.2
  intro J _ g gm li
  exact (Rotation.independentAt_iff ι _).mp (independenceAtMarked j α e ι mark J g gm li)

end
end I4Descenso.PrintedRotation
