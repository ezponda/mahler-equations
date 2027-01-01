import BandDerivationDetect
import BandDifferentialDegree

/-! A single finite detecting family and one degree constant on the
rational coordinate field. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

local instance : IsAlgClosed K := by
  let _ : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  exact IsAlgClosure.isAlgClosed ℚ

private theorem bandTranscendentalOfNonconstant {F : Type} [Field F] [Algebra K F]
    (y : F) (hy : ∀ a : K, y ≠ algebraMap K F a) : Transcendental K y := by
  intro alg
  have deg : (minpoly K y).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible alg.isIntegral)
  have eval := minpoly.aeval K y
  rw [Polynomial.eq_X_add_C_of_degree_eq_one deg,(minpoly.monic alg.isIntegral).leadingCoeff,
    Polynomial.C_1,one_mul,map_add,Polynomial.aeval_X,Polynomial.aeval_C,add_eq_zero_iff_eq_neg] at eval
  exact hy (-(minpoly K y).coeff 0) (by simpa using eval)

/-- The basis of the derivation space detects every nonconstant input,
and its derivative and logarithmic-derivative degree bounds are uniform. -/
theorem bandFiniteDerivations {S F : Type} [Fintype S] [Field F] [Algebra K F] (x : S → Fˣ)
    (rep : ∀ y : F, ∃ H, BandRationalDegree (fun p => (x p : F)) H y) :
    ∃ (r C : ℕ) (D : Fin r → Derivation K F F),
      (∀ y : F, (∀ a : K, y ≠ algebraMap K F a) → ∃ j, D j y ≠ 0) ∧
      (∀ j H y, BandRationalDegree (fun p => (x p : F)) H y →
        BandRationalDegree (fun p => (x p : F)) (2*H+C) (D j y)) ∧
      (∀ j (b : S → ℤ), BandRationalDegree (fun p => (x p : F)) C
        (D j (↑(∏ p, x p ^ b p : Fˣ) : F) / (↑(∏ p, x p ^ b p : Fˣ) : F))) := by
  let e : Derivation K F F →ₗ[F] (S → F) :=
    { toFun := fun d p => d (x p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective e := by
    intro d d' eq
    ext y
    obtain ⟨H,N,Q,_,_,_,hy⟩ := rep y
    have coords (p : S) : d (x p) = d' (x p) := congrFun eq p
    have pol (P : MvPolynomial S K) : d (aeval (fun p => (x p : F)) P) =
        d' (aeval (fun p => (x p : F)) P) := by
      rw [bandAEvalDerivation,bandAEvalDerivation]
      simp only [coords]
    rw [hy,d.leibniz_div,d'.leibniz_div,pol,pol]
  let _ : Module.Finite F (Derivation K F F) := Module.Finite.of_injective e inj
  let r := Module.finrank F (Derivation K F F)
  let basis : Module.Basis (Fin r) F (Derivation K F F) := Module.finBasis F _
  have detect (y : F) (notConst : ∀ a : K, y ≠ algebraMap K F a) : ∃ j, basis j y ≠ 0 := by
    obtain ⟨d,hd⟩ := bandTranscendentalDerivation y (bandTranscendentalOfNonconstant y notConst)
    by_contra no
    push Not at no
    let ev : Derivation K F F →ₗ[F] F := ⟨⟨fun d => d y, fun _ _ => rfl⟩,fun _ _ => rfl⟩
    have zero : ev d = 0 := by
      conv_lhs => rw [← basis.sum_repr d]
      rw [map_sum]
      exact sum_eq_zero fun j _ => by simp [ev,no]
    exact one_ne_zero (hd.symm.trans zero)
  have deriv (j : Fin r) := derivativeDegreeOfRationalCoordinates (fun p => (x p : F)) (basis j)
    (fun p => by
      obtain ⟨H,P,Q,_,_,n,e⟩ := rep (basis j (x p))
      exact ⟨P,Q,n,e⟩)
  choose v vd using deriv
  choose l ld using fun j : Fin r => bandDegree_charLogBound x (basis j) rep
  let C := (univ : Finset (Fin r)).sup fun j => max (v j) (l j)
  refine ⟨r,C,basis,detect,fun j H y h => ?_,fun j b => ?_⟩
  · apply bandDegree_mono _ (vd j H y h)
    exact Nat.add_le_add_left ((le_max_left _ _).trans (le_sup (f := fun j => max (v j) (l j)) (mem_univ j))) _
  · exact bandDegree_mono ((le_max_right _ _).trans (le_sup (f := fun j => max (v j) (l j)) (mem_univ j))) (ld j b)

end ArticleI.Manuscript
