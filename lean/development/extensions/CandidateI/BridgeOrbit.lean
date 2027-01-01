import CandidateI.Orbits

/-!
# Proposition 16.5 (`orbitcriterion`), the converse step as printed

Article I, Proposition `orbitcriterion`, proof: "Conversely, if `D(0) = 1` and `D` divides a
nonzero `P ∈ A_𝓜` in `A`, then `supp D ⊆ L(P) ⊆ W`", with `A_𝓜 = K[X^{ν(m)} : m ∈ 𝓜]`
(`Orbits.orbitAlgebra`) and `W = span_ℚ {ν(m) : m ∈ 𝓜}`. The exponents of an element of `A_𝓜`
lie in `ν(𝓜)` (`support_mem_of_mem_orbitAlgebra`), and `Forms.support_le_of_dvd` (Lemma `width`)
concludes.
Only this last step is proved here. The equivalence of the proposition, for a general symbol, is
`Orbits.orbit_iff_monoid`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto Finset MvPolynomial
open BetaI
open scoped Classical

namespace CandidateI.BridgeOrbit
noncomputable section

variable {S : Alphabet}

theorem support_mem_of_mem_orbitAlgebra (G : AddSubmonoid (Expn S)) {P : MvPolynomial S K}
    (hP : P ∈ Orbits.orbitAlgebra G) : ∀ a ∈ P.support, a ∈ G := by
  have h : P ∈ Submodule.span K (Orbits.monos G) := by
    rw [← Orbits.orbitAlgebra_eq_span]
    exact hP
  clear hP
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    intro a ha
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)]
    exact hg
  | zero =>
    intro a ha
    simp at ha
  | add x y _ _ hx hy =>
    intro a ha
    rcases Finset.mem_union.mp (MvPolynomial.support_add ha) with h | h
    · exact hx a h
    · exact hy a h
  | smul c x _ hx =>
    intro a ha
    exact hx a (MvPolynomial.support_smul ha)

/-- **The converse step**: `D(0) = 1`, `D ∣ P`, `0 ≠ P ∈ A_𝓜` give `supp D ⊆ W`. -/
theorem orbit_converse (G : AddSubmonoid (Expn S)) {D P : MvPolynomial S K} (hP : P ≠ 0)
    (hPA : P ∈ Orbits.orbitAlgebra G) (hD : D ∣ P) (h0 : constantCoeff D = 1) :
    ∀ b ∈ D.support, Width.vec b ∈ Submodule.span ℚ (Width.vec '' (G : Set (Expn S))) :=
  Forms.support_le_of_dvd hP hD (by rw [h0]; exact one_ne_zero)
    (fun a ha => Submodule.subset_span ⟨a, support_mem_of_mem_orbitAlgebra G hPA a ha, rfl⟩)

/-- **The converse step, for a multiplicative monoid `𝓜`**: `W = span_ℚ {ν(m) : m ∈ 𝓜}`. -/
theorem orbit_converse_monoid (M : Submonoid ℕ) {D P : MvPolynomial S K} (hP : P ≠ 0)
    (hPA : P ∈ Orbits.orbitAlgebra (Orbits.expMonoid M)) (hD : D ∣ P)
    (h0 : constantCoeff D = 1) :
    ∀ b ∈ D.support, Width.vec b ∈
      Submodule.span ℚ (Width.vec '' {g : Expn S | index S g ∈ M}) := by
  have hset : ((Orbits.expMonoid M : AddSubmonoid (Expn S)) : Set (Expn S)) =
      {g : Expn S | index S g ∈ M} := by
    ext g
    exact Orbits.mem_expMonoid M g
  intro b hb
  have h := orbit_converse (Orbits.expMonoid M) hP hPA hD h0 b hb
  rwa [hset] at h

end
end CandidateI.BridgeOrbit
