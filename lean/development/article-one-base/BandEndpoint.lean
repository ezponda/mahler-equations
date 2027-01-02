import BandFactorGrouping
import BandNonbinomial

/-! Lemma 10.2 (Rational operators) reduced to the case of separated monomials. -/
namespace ArticleI.Manuscript
open Finset Filter MvPolynomial
open scoped Classical

/-- Except for the separate nonbinomial monomial estimate, the band
proposition follows for the actual rational operators. -/
theorem bandRankOfSeparatedMonomials (separation : SeparatedMonomials) : BandRank := by
  classical
  intro S hs I _ B regular independent J
  by_cases occupied : Nonempty (↥S)
  · letI := occupied
    by_contra fail
    push Not at fail
    have failure : ∀ C > (1:ℝ), ∀ η > (0:ℝ), ∀ L₀ > (1:ℝ),
        ∃ L ≥ L₀, ∃ centres : Fin J → (S → ℝ),
          Submodule.span K ((fun a i => MvPowerSeries.coeff a (B i)) ''
            {a | L ≤ (index S a : ℝ) ∧ (index S a : ℝ) ≤ C*L ∧
              ∀ j, η ≤ ‖(fun p : S => (a p : ℝ)/Real.log L) - centres j‖}) ≠ ⊤ := by
      intro C gt η hp L₀ hl
      obtain ⟨L,hL,centres,neg⟩ := fail C η L₀ gt hp hl
      refine ⟨L,hL,centres,?_⟩
      simpa only [Set.image,Set.mem_ofPred_eq,and_assoc,eq_comm] using neg
    obtain ⟨H,D,A,T,c,Y,norm,large,_,directions,rows,cluster⟩ :=
      groupedBandCountersequence S hs B regular J failure
    let v : Y → S → ℝ := Subtype.val
    let B' (n : ℕ) := ∑ i, c n i • B i
    have vone (j : Y) : ∑ p : S, Real.log (p.val : ℝ)*v j p = 1 :=
      (directions j.val j.property).2
    have other (j : Y) : v j ≠ 0 := by
      intro zero
      simpa [zero] using vone j
    have group (ε : ℝ) (hp : 0 < ε) : ∀ᶠ n in atTop,
        ∃ (U : MvPolynomial S K) (E : Y → MvPolynomial S K),
          A n = D*U + ∑ j, E j ∧ ∀ j a, a ∈ (E j).support →
            dist (fun p : S => (a p : ℝ)/T n) (v j) < ε :=
      (cluster ε hp).mono (fun _ ⟨U,E,eq,close,_⟩ => ⟨U,E,eq,close⟩)
    have constNZ (P : MvPolynomial S K) (dvd : P ∣ D) : constantCoeff P ≠ 0 := by
      obtain ⟨Q,eq⟩ := dvd
      rw [eq,map_mul] at norm
      exact left_ne_zero_of_mul (by rw [norm]; exact one_ne_zero)
    by_cases nonbinomial : ∃ P : MvPolynomial S K, P ∣ D ∧ Irreducible P ∧ 3 ≤ P.support.card
    · obtain ⟨P,dvd,irr,terms⟩ := nonbinomial
      have survives (n : ℕ) : ¬ P ∣ A n := fun div => irr.not_isUnit ((rows n).2.2.1 div dvd)
      exact nonbinomialBandContradiction separation S P D irr (constNZ P dvd) terms dvd T large
        v Subtype.val_injective other A H (fun n => (rows n).2.1) survives group
    · have factors (P : MvPolynomial S K) (dvd : P ∣ D) (irr : Irreducible P) : P.support.card = 2 := by
        have lt : P.support.card < 3 := lt_of_not_ge (fun ge => nonbinomial ⟨P,dvd,irr,ge⟩)
        have coeff0 : P.coeff 0 ≠ 0 := constNZ P dvd
        have has : 0 ∈ P.support := mem_support_iff.mpr coeff0
        have two : 2 ≤ P.support.card := by
          by_contra no
          have singleton : P.support.card = 1 := by
            have := card_pos.mpr ⟨0,has⟩
            omega
          have onlyZero : ∀ a ∈ P.support, a = 0 := by
            obtain ⟨a,hs⟩ := card_eq_one.mp singleton
            have e : 0 = a := by simpa [hs] using has
            simp [hs,← e]
          have e := eq_monomial_of_support_subset_singleton onlyZero
          apply irr.not_isUnit
          rw [e,monomial_zero']
          exact (isUnit_iff_ne_zero.mpr coeff0).map C
        omega
      exact binomialBandFactorContradiction S hs D norm factors T large v Subtype.val_injective
        vone A B' H (fun n => (rows n).2.1) (fun n => (rows n).2.2.2) group
        (fun n => independentBandCombinationNotRay S B independent (c n) (rows n).1)
  · have empty : IsEmpty (↥S) := not_nonempty_iff.mp occupied
    let _ := empty
    have mem (i : I) : B i ∈ rayOperators S := by
      have eq : B i = (C (MvPowerSeries.coeff (0 : S →₀ ℕ) (B i)) : MvPolynomial S K) := by
        ext a
        have iz : a = 0 := Finsupp.ext (fun p => isEmptyElim p)
        subst a
        simp
      rw [eq]
      exact Submodule.subset_span (Or.inr ⟨_,rfl⟩)
    have no : IsEmpty I := ⟨fun i => (independent.ne_zero i) (by
      change Submodule.Quotient.mk (B i) = (0 : RowRing S ⧸ rayOperators S)
      exact (Submodule.Quotient.mk_eq_zero (rayOperators S)).mpr (mem i))⟩
    let _ := no
    exact ⟨2,1,2,by norm_num,by norm_num,by norm_num,fun _ _ _ => Subsingleton.elim _ _⟩

end ArticleI.Manuscript
