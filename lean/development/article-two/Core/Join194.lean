import Core.Criterion193
noncomputable section
namespace II194
open II106 II150 II151 MvPolynomial
variable {Ω E : Type} [Field Ω] [Field E] [Infinite E] [Algebra Ω E]
    {K L : Type} [Field K] [NormedField L] {l : ℕ} [Fact l.Prime]
    [NormedAlgebra ℚ_[l] L] {j : K →+* L} {I : Type} {G : I → Type}
    {J : Type}

theorem join (s : Columns l j G) (X₀ : Fin s.dim → E) (Y : J → E)
    (D : Set (Fin s.dim → Ω)) (den : dense D)
    (gen : AlgebraicIndependent Ω Y)
    (stable : ∀ P : MvPolynomial (Fin s.dim ⊕ J) Ω,
      aeval (Sum.elim X₀ Y) P = 0 → ∀ k ∈ D,
        aeval (Sum.elim (plus s X₀ (algebraMap Ω E ∘ k)) Y) P = 0) :
    AlgebraicIndependent Ω (Sum.elim X₀ Y) := by
  let f := algebraMap Ω E
  let e := sumAlgEquiv Ω (Fin s.dim) J
  let g := (aeval Y : MvPolynomial J Ω →ₐ[Ω] E).toRingHom
  have inj : Function.Injective g := gen
  rw [algebraicIndependent_iff]
  intro P van
  let Q := MvPolynomial.map g (e P)
  have read (z : Fin s.dim → E) : eval z Q = aeval (Sum.elim z Y) P := by
    have H : ((eval z).comp (MvPolynomial.map g)).comp e.toAlgHom.toRingHom =
        (aeval (Sum.elim z Y) : MvPolynomial (Fin s.dim ⊕ J) Ω →ₐ[Ω] E).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [e,g,sumAlgEquiv_C_inl]
      · rintro (a|a) <;> simp [e,g,sumAlgEquiv_X_inl,sumAlgEquiv_X_inr]
    exact DFunLike.congr_fun H P
  have Z : pullTranslation s (RingHom.id E) X₀ Q = 0 := by
    apply denseChange f den
    intro k hk
    rw [pullTranslationEval]
    change eval (plus s X₀ (algebraMap Ω E ∘ k)) Q = 0
    rw [read]
    exact stable P van k hk
  have qz : Q = 0 := by
    apply MvPolynomial.funext
    intro z
    obtain ⟨y,rfl⟩ := plusOnto s X₀ z
    exact (pullTranslationEval s (RingHom.id E) X₀ y Q).symm.trans (by rw [Z,map_zero,map_zero])
  apply e.injective
  apply MvPolynomial.map_injective (f:=g) inj
  rw [map_zero,map_zero]
  exact qz

theorem excluded {q : ℕ} (t : Data l q I G) (i : I) (a : Ω)
    (h : red Ω (t.A i) = Polynomial.C a) : ¬ tests Ω t := by
  intro T
  apply T.2.1 i 1 ⟨one_pos,Nat.coprime_one_left _⟩
  refine ⟨0,fun y => ?_⟩
  simp [divA,h,Polynomial.rootMultiplicity_C]
end II194
