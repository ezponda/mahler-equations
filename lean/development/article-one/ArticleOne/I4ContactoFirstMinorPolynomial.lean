import ArticleOne.I4ContactoFirstMinorAlgebra

open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section

abbrev MinorRing (Y J : Type) := Form (Y ⊕ J)

def minorZ (Y J : Type) : MinorRing Y J := X none
def minorSlow {Y J : Type} (i : Y) : MinorRing Y J := X (some (.inl i))
def minorPrivate {Y J : Type} (i : J) : MinorRing Y J := X (some (.inr i))

private def firstExponent {k r m : ℕ} (u : FirstMinorColumns k r m) : Blocks k r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (u j).val)

private theorem firstExponent_injective (k r m : ℕ) :
    Function.Injective (firstExponent (k:=k) (r:=r) (m:=m)) := by
  intro u v e
  funext j
  apply Fin.ext
  exact congrArg (fun w : Blocks k r →₀ ℕ => w j) e

private def specializeSlow (Y J : Type) : MinorRing Y J →ₐ[K] MvPolynomial J (Form Empty) :=
  aeval (assign (C (X none)) (Sum.elim (fun _ : Y => 0) X))

private theorem specializeFirstCoeff (Y J : Type) (F : Form Empty) :
    specializeSlow Y J (aeval (assign (minorZ Y J) (fun _ : Empty => 0)) F) = C F := by
  have e : (specializeSlow Y J).comp (aeval (assign (minorZ Y J) (fun _ : Empty => 0))) =
      IsScalarTower.toAlgHom K (Form Empty) (MvPolynomial J (Form Empty)) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i)
    · simp [specializeSlow,assign,minorZ,algebraMap_eq]
    · exact i.elim
  exact DFunLike.congr_fun e F

theorem firstMinorColumnTest (Y : Type) {k r m : ℕ} (c : FirstMinorColumns k r m → Form Empty)
    (e : ∑ i, aeval (assign (minorZ Y (Blocks k r)) (fun _ : Empty => 0)) (c i) *
      firstMinorInput minorPrivate i = 0) : ∀ i, c i = 0 := by
  have mapped := congrArg (specializeSlow Y (Blocks k r)) e
  rw [map_sum,map_zero] at mapped
  have val (i : FirstMinorColumns k r m) :
      specializeSlow Y (Blocks k r)
        (aeval (assign (minorZ Y (Blocks k r)) (fun _ : Empty => 0)) (c i) *
          firstMinorInput minorPrivate i) = monomial (firstExponent i) (c i) := by
    rw [map_mul,specializeFirstCoeff,monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
    simp [firstMinorInput,powers,specializeSlow,assign,minorPrivate,firstExponent]
  simp only [val] at mapped
  intro i
  have coeff := congrArg (fun q : MvPolynomial (Blocks k r) (Form Empty) => q.coeff (firstExponent i)) mapped
  change _ = (0 : Form Empty) at coeff
  rw [coeff_sum,sum_eq_single_of_mem i (mem_univ i)] at coeff
  · simpa [coeff_monomial] using coeff
  · intro j _ ne
    rw [coeff_monomial,ite_eq_right (fun same => ne (firstExponent_injective k r m same))]

theorem minorSlowEval {Y J A : Type} [CommRing A] [Algebra K A]
    (z : A) (y : Y → A) (x : J → A) (P : Form Y) :
    aeval (assign z (Sum.elim y x)) (aeval (assign (minorZ Y J) minorSlow) P) =
      aeval (assign z y) P := by
  have eq : (aeval (assign z (Sum.elim y x))).comp (aeval (assign (minorZ Y J) minorSlow)) =
      aeval (assign z y) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i) <;> simp [assign,minorZ,minorSlow]
  exact DFunLike.congr_fun eq P

theorem minorPrivateEval {Y J A : Type} [CommRing A] [Algebra K A]
    (z : A) (y : Y → A) (x : J → A) (P : Form J) :
    aeval (assign z (Sum.elim y x)) (aeval (assign (minorZ Y J) minorPrivate) P) =
      aeval (assign z x) P := by
  have eq : (aeval (assign z (Sum.elim y x))).comp (aeval (assign (minorZ Y J) minorPrivate)) =
      aeval (assign z x) := by
    apply MvPolynomial.algHom_ext
    rintro (_ | i) <;> simp [assign,minorZ,minorPrivate]
  exact DFunLike.congr_fun eq P

theorem signedFirstDescentInPolynomialRing (Y : Type) [Fintype Y] (r d : ℕ) :
    let k := Fintype.card Y+1
    let J := Blocks k r
    ∃ C : ℕ, ∀ (h : ℕ) (E : Fin k → MinorRing Y J),
      privateSystem (Ideal.span (Set.range E)) (minorZ Y J) minorSlow minorPrivate h d →
      ∃ (D : Form Y) (P : Form J), D ≠ 0 ∧ P ≠ 0 ∧ Degrees (C*h) C D ∧ Degrees (C*h) C P ∧
        ∃ L : Fin k → MinorRing Y J,
          aeval (assign (minorZ Y J) minorSlow) D * aeval (assign (minorZ Y J) minorPrivate) P =
            ∑ i, L i * E i := by
  obtain ⟨_,C,_,step⟩ := signedFirstDescentInAlgebra Y r d
  refine ⟨C,?_⟩
  intro h E system
  obtain ⟨D,P,dNZ,pNZ,dDegree,pDegree,mem⟩ :=
    step _ _ minorSlow minorPrivate h (Ideal.span (Set.range E)) system (firstMinorColumnTest Y)
  exact ⟨D,P,dNZ,pNZ,dDegree,pDegree,descentIdealIdentity E mem⟩

end
end I4Contacto
