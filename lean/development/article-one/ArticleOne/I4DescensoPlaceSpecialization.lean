import ArticleOne.I4DescensoPlaceConvergence
import ArticleOne.I4DescensoRationalGrowth

namespace I4Descenso.Specialization
open ArticleI MvPolynomial
open scoped Classical
noncomputable section

variable {E : Type*} [NormedField E] [CompleteSpace E]
variable (σ : ArticleI.K →+* E)

def IndependentAt {I : Type*} (y : I → E) : Prop :=
  let _ := σ.toAlgebra
  AlgebraicIndependent ArticleI.K y

def IndependenceFor (α : ArticleI.K) (I : Type) : Prop :=
  ∀ (f : I → Series), (∀ i, f i ∈ operatorSeries) →
    LinearIndependent ArticleI.K (fun i => cl (f i)) →
    IndependentAt σ (fun i => value σ (f i) (σ α))

omit [CompleteSpace E] in
theorem operatorConverges {f : Series} (h : f ∈ operatorSeries) :
    Converges σ f := by
  obtain ⟨S,sol⟩ := h
  exact converges σ sol

/-- A convergent rational residual contributes a scalar in the embedded coefficient field. -/
theorem rationalValue {r : Series} {α : ArticleI.K} (hr : r ∈ rational)
    (conv : Summable (fun n => ‖term σ r (σ α) n‖)) :
    ∃ k : ArticleI.K, value σ r (σ α) = σ k := by
  obtain ⟨k,reg⟩ := regularAt σ hr conv.of_norm.hasSum conv
  exact ⟨k,regularSum σ reg conv.of_norm.hasSum conv⟩

/-- Affine substitution with coefficients in the prescribed embedding, at an arbitrary
complete normed target. The original list need not coincide with the auxiliary list. -/
theorem auxiliaryAt {I J : Type} [Fintype J] (f : I → Series) (g : J → Series)
    (fmem : ∀ i, f i ∈ operatorSeries) (gmem : ∀ j, g j ∈ operatorSeries)
    (li : LinearIndependent ArticleI.K (cl ∘ f))
    (inside : ∀ i, cl (f i) ∈ Submodule.span ArticleI.K (Set.range (cl ∘ g)))
    (α : ArticleI.K) (lt : ‖σ α‖ < 1)
    (ind : let _ := charZero_of_injective_ringHom σ.injective
           AlgebraicIndependent ℚ (fun j => value σ (g j) (σ α))) :
    IndependentAt σ (fun i => value σ (f i) (σ α)) := by
  let _ := charZero_of_injective_ringHom σ.injective
  let _ := σ.toAlgebra
  let _ : IsScalarTower ℚ ArticleI.K E := IsScalarTower.of_algebraMap_eq fun q =>
    (map_ratCast σ q).symm
  let y i := value σ (f i) (σ α)
  let z j := value σ (g j) (σ α)
  have fval (i : I) : HasSum (term σ (f i) (σ α)) (y i) :=
    (operatorConverges σ (fmem i) _ lt).of_norm.hasSum
  have gval (j : J) : HasSum (term σ (g j) (σ α)) (z j) :=
    (operatorConverges σ (gmem j) _ lt).of_norm.hasSum
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ArticleI.K).mp (inside i)
  have ex (i : I) : ∃ k : K, y i - (∑ j, σ (c i j) * z j) = σ k := by
    let r := f i - ∑ j, c i j • g j
    have hr : r ∈ rational := by
      apply (Submodule.Quotient.mk_eq_zero rational).mp
      change cl r = 0
      rw [show r = f i - ∑ j, c i j • g j from rfl,map_sub,map_sum,sub_eq_zero]
      simpa only [map_smul,Function.comp_apply] using (hc i).symm
    have hmem : r ∈ operatorSpace := operatorSpace.sub_mem (fmem i)
      (operatorSpace.sum_mem fun j _ => operatorSpace.smul_mem (c i j) (gmem j))
    have conv := operatorConverges σ (show r ∈ operatorSeries from hmem) (σ α) lt
    have hs := (fval i).sub (linearSum σ gval (c i))
    have eq (n : ℕ) : term σ r (σ α) n =
        term σ (f i) (σ α) n - term σ (∑ j, c i j • g j) (σ α) n := by
      simp only [r,term,map_sub,sub_mul]
    have vals : HasSum (term σ r (σ α)) (y i - ∑ j, σ (c i j) * z j) := by
      exact (funext eq).symm ▸ hs
    obtain ⟨k,hk⟩ := rationalValue σ hr conv
    exact ⟨k,vals.tsum_eq.symm.trans hk⟩
  choose k hk using ex
  let B := Module.Basis.span li
  let F := B.constr K (fun i => (X i - C (k i) : MvPolynomial I K))
  obtain ⟨G,eq⟩ := F.exists_extend
  have act (i : I) : G (cl (f i)) = X i - C (k i) := by
    have m := DFunLike.congr_fun eq (B i)
    rw [LinearMap.comp_apply,show F (B i) = _ from Module.Basis.constr_basis B K _ i] at m
    simpa [B] using m
  let u (i : I) : MvPolynomial J K := C (k i) + ∑ j, C (c i j)*X j
  let v (j : J) := G (cl (g j))
  have undo : (aeval v).comp (aeval u) = AlgHom.id K (MvPolynomial I K) := by
    apply algHom_ext
    intro i
    have m := congrArg G (hc i)
    simp only [map_sum,map_smul,Function.comp_apply,act,smul_eq_C_mul] at m
    simp only [AlgHom.comp_apply,aeval_X,u,map_add,map_sum,map_mul,aeval_C,
      algebraMap_eq,v,AlgHom.id_apply]
    rw [m,add_sub_cancel]
  have eval : (aeval z).comp (aeval u) = aeval y := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,u,map_add,map_sum,map_mul,aeval_C]
    exact (sub_eq_iff_eq_add.mp (hk i)).symm
  apply algebraicIndependent_iff.mpr
  intro P van
  rw [← eval,AlgHom.comp_apply] at van
  have zero := algebraicIndependent_iff.mp (ind.extendScalars ArticleI.K) _ van
  have m := DFunLike.congr_fun undo P
  rw [AlgHom.comp_apply,zero,map_zero,AlgHom.id_apply] at m
  exact m.symm

end
end I4Descenso.Specialization
