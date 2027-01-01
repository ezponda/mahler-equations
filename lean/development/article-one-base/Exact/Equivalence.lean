import Exact.Rectangles

/-! Equivalence with the subfamily criterion. The direction from values
to classes uses only convergent evaluation and rational regularity. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {ι : Type} [Fintype ι] {f : ι → Series} {α : K} {y : ι → ℂ}

omit [Fintype ι] in
theorem baseChange (x : ι → ℂ) :
    AlgebraicIndependent ℚ x ↔ AlgebraicIndependent K x :=
  by
    let : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
    exact ⟨fun h => h.extendScalars K, fun h => h.restrictScalars (algebraMap ℚ K).injective⟩

theorem affineZero {c : ι → K} {k : K} (h : affine c k = 0) : ∀ i, c i = 0 := by
  classical
  have hk := congrArg (aeval (fun _ : ι => (0:K))) h
  simp [affine] at hk
  intro i
  have hi := congrArg (aeval (fun j : ι => if j = i then (1:K) else 0)) h
  simpa [affine,hk] using hi

theorem classesOfValues (v : Values f α y) (ai : AlgebraicIndependent K y) :
    LinearIndependent K (cl ∘ f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hr : ∑ i, c i • f i ∈ rational := by
    apply (Submodule.Quotient.mk_eq_zero rational).mp
    change cl _ = 0
    simpa only [map_sum,map_smul,Function.comp_apply] using hc
  obtain ⟨k,hk⟩ := regularAt hr (linearSum v c)
  apply affineZero (k := k)
  apply algebraicIndependent_iff.mp ai
  exact RingHom.mem_ker.mp (killsGenerators v (Ideal.subset_span ⟨c,k,hk,rfl⟩))

theorem generatorsTrivial (v : Values f α y) (li : LinearIndependent K (cl ∘ f)) :
    Ideal.span (generators f α) = ⊥ := by
  apply bot_unique
  apply Ideal.span_le.mpr
  rintro p ⟨c,k,hk,rfl⟩
  have hr : ∑ i, c i • f i ∈ rational := by
    obtain ⟨N,D,h,_⟩ := hk
    exact ⟨N,D,h⟩
  have e := (Submodule.Quotient.mk_eq_zero rational).mpr hr
  change cl _ = 0 at e
  rw [map_sum] at e
  have hc : ∀ i, c i = 0 := (Fintype.linearIndependent_iff.mp li) c
    (by simpa only [map_smul,Function.comp_apply] using e)
  have he := regularSum hk (linearSum v c)
  have hz : k = 0 := by
    apply embed.injective
    simp [hc] at he
    exact he.symm.trans (map_zero embed).symm
  simp [affine,hc,hz]

theorem atPointIff {S : Alphabet} (ha : InDisc α) :
    AtPoint S α ↔ IndependentAt S α := by
  refine ⟨?_,specialize ha⟩
  intro h I inst g hg li z v
  obtain ⟨_,u,w,_,eq⟩ := h I g hg
  have e : u = z := funext fun i => (w i).unique (v i)
  subst u
  rw [generatorsTrivial v li] at eq
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hp' : p ∈ RingHom.ker (aeval z : MvPolynomial I K →ₐ[K] ℂ).toRingHom :=
    RingHom.mem_ker.mpr hp
  rwa [eq,Ideal.mem_bot] at hp'
end ArticleI
