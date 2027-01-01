import ArticleOne.I4BaseFunctionalIdeal
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.BigOperators.Finsupp.Basic

noncomputable section
namespace I4Base.CoeffExtension
open MvPolynomial
open scoped Classical
variable {K L J : Type} [Field K] [Field L] [Algebra K L]

abbrev extend : PowerSeries K →+* PowerSeries L := PowerSeries.map (algebraMap K L)

private theorem extract (c : L →ₗ[K] K) (g : J → PowerSeries K) (P : MvPolynomial J L)
    (n : ℕ) :
    c (PowerSeries.coeff n (aeval (extend ∘ g) P)) =
      PowerSeries.coeff n (aeval g (∑ t ∈ P.support, monomial t (c (P.coeff t)))) := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, aeval_monomial]
  apply Finset.sum_congr rfl
  intro t _
  have ep : (t.prod fun j m => ((extend : PowerSeries K →+* PowerSeries L) ∘ g) j ^ m) =
      extend (t.prod fun j m => g j ^ m) := by
    simp [Finsupp.prod]
  rw [ep,PowerSeries.algebraMap_apply,PowerSeries.coeff_C_mul,PowerSeries.coeff_map,
    PowerSeries.algebraMap_apply,PowerSeries.coeff_C_mul,Algebra.algebraMap_self_apply,mul_comm (P.coeff t),
    ← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  simp

/-- Extending the coefficient field of the power series preserves algebraic independence. -/
theorem independent (g : J → PowerSeries K) (ind : AlgebraicIndependent K g) :
    AlgebraicIndependent L (extend ∘ g : J → PowerSeries L) := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  intro P Q h
  have zero : aeval (extend ∘ g) (P-Q) = (0 : PowerSeries L) := by rw [map_sub,h,sub_self]
  apply sub_eq_zero.mp
  ext t
  change (P-Q).coeff t = (0 : L)
  let B := Module.Free.chooseBasis K L
  apply B.repr.injective
  ext i
  have evalZero : aeval g (∑ s ∈ (P-Q).support, monomial s (B.coord i ((P-Q).coeff s))) = 0 := by
    apply PowerSeries.ext
    intro n
    rw [← extract (B.coord i),zero,map_zero,map_zero,map_zero]
  have polZero := (algebraicIndependent_iff_injective_aeval.mp ind) (evalZero.trans (map_zero _).symm)
  have hc := congrArg (fun p : MvPolynomial J K => p.coeff t) polZero
  by_cases mem : t ∈ (P-Q).support
  · simpa [coeff_sum,coeff_monomial,mem,Module.Basis.coord_apply] using hc
  · rw [notMem_support_iff.mp mem,map_zero,Finsupp.zero_apply]
end I4Base.CoeffExtension

namespace I4Base.CoeffExtension
open MvPolynomial
open scoped Classical

theorem independenceOfFractionRing {R F E J : Type} [CommRing R] [IsDomain R]
    [Field F] [Field E] [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E]
    [IsScalarTower R F E] (g : J → E) (ind : AlgebraicIndependent R g) :
    AlgebraicIndependent F g := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  intro P Q rel
  let T := P - Q
  have tz : aeval g T = 0 := by simp [T,rel]
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) T.support T.coeff
  choose v hv using fun t : T.support => h t t.property
  let U : MvPolynomial J R := ∑ t ∈ T.support.attach, monomial t.val (v t)
  have he : MvPolynomial.map (algebraMap R F) U = C (algebraMap R F (d : R)) * T := by
    unfold U
    simp only [map_sum,map_monomial,hv,Algebra.smul_def]
    rw [Finset.sum_attach T.support (fun t => monomial t (algebraMap R F (d : R) * T.coeff t))]
    conv_rhs => rw [T.as_sum]
    simp only [Finset.mul_sum,C_mul_monomial]
  have hi : aeval g (R := R) U = 0 := by
    rw [← aeval_map_algebraMap F,he,map_mul,tz,mul_zero]
  have uz := (algebraicIndependent_iff_injective_aeval.mp ind) (hi.trans (map_zero _).symm)
  rw [uz,map_zero] at he
  have dn : algebraMap R F (d : R) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
      (nonZeroDivisors.ne_zero d.property)
  apply sub_eq_zero.mp
  by_contra tn
  exact mul_ne_zero ((map_ne_zero_iff _ (C_injective J F)).mpr dn) tn he.symm
end I4Base.CoeffExtension

namespace I4Base.CoeffExtension
open MvPolynomial
open scoped Polynomial
variable {K L J : Type} [Field K] [Field L] [Algebra K L]

local notation "z" => (PowerSeries.X : PowerSeries K)

theorem polynomialIndependent (g : J → PowerSeries K)
    (ind : AlgebraicIndependent K (Sum.elim g (fun _ : Unit => z))) :
    AlgebraicIndependent K[X] g := by
  let A := Algebra.adjoin K (Set.range (fun _ : Unit => z))
  have ha : AlgebraicIndependent A g := (AlgebraicIndependent.sumElim_iff.mp ind).2
  let u : K[X] →ₐ[K] A := (Polynomial.aeval z).codRestrict A fun p => by
    change Polynomial.aeval z p ∈ Algebra.adjoin K (Set.range (fun _ : Unit => z))
    rw [Set.range_const (ι := Unit)]
    exact Polynomial.aeval_mem_adjoin_singleton K z
  let _ : Algebra K[X] A := u.toRingHom.toAlgebra
  have tower : IsScalarTower K[X] A (PowerSeries K) := .of_algebraMap_eq fun p => by
    change (algebraMap K[X] (PowerSeries K)) p = Polynomial.aeval z p
    have eq : Polynomial.aeval (R := K) z = Polynomial.coeToPowerSeries.algHom K := by
      apply Polynomial.algHom_ext
      simp [Polynomial.coeToPowerSeries.algHom_apply]
    rw [eq]
    rfl
  have inc : Function.Injective (algebraMap K[X] (PowerSeries K)) := by
    intro p q eq
    simpa only [PowerSeries.algebraMap_apply' K, Algebra.algebraMap_self, PowerSeries.map_id,id_eq,
      Polynomial.coe_inj] using eq
  exact ha.restrictScalars (fun p q h => inc (by
    simp only [IsScalarTower.algebraMap_apply K[X] A (PowerSeries K),h]))

theorem withVariable (g : J → PowerSeries K) (ind : AlgebraicIndependent K[X] g) :
    AlgebraicIndependent K (Sum.elim g (fun _ : Unit => z)) := by
  have hx : AlgebraicIndependent K (fun _ : Unit => (Polynomial.X : K[X])) :=
    algebraicIndependent_unique_type_iff.mpr (Polynomial.transcendental_X K)
  simpa only [Function.comp_def,PowerSeries.algebraMap_apply' K,Algebra.algebraMap_self,
    PowerSeries.map_id,id_eq,Polynomial.coe_X] using hx.sumElim_comp ind

def polynomialLaurent : K[X] →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (Polynomial.coeToPowerSeries.ringHom)

theorem polynomialLaurent_injective : Function.Injective (polynomialLaurent (K := K)) :=
  HahnSeries.ofPowerSeries_injective.comp (Polynomial.coe_injective K)

def rationalLaurent : FractionRing K[X] →+* LaurentSeries K :=
  IsFractionRing.lift polynomialLaurent_injective

theorem overRational (g : J → PowerSeries K) (ind : AlgebraicIndependent K[X] g) :
    letI : Algebra (FractionRing K[X]) (LaurentSeries K) := rationalLaurent.toAlgebra
    AlgebraicIndependent (FractionRing K[X]) (HahnSeries.ofPowerSeries ℤ K ∘ g) := by
  let _ : Algebra (FractionRing K[X]) (LaurentSeries K) := rationalLaurent.toAlgebra
  let _ : Algebra K[X] (LaurentSeries K) := polynomialLaurent.toAlgebra
  have tower : IsScalarTower K[X] (FractionRing K[X]) (LaurentSeries K) :=
    .of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap polynomialLaurent_injective p).symm
  let u : PowerSeries K →ₐ[K[X]] LaurentSeries K :=
    ⟨HahnSeries.ofPowerSeries ℤ K,fun _ => rfl⟩
  exact independenceOfFractionRing _ (ind.map' (f := u) HahnSeries.ofPowerSeries_injective)

theorem polynomialOfRational (g : J → PowerSeries K)
    (ind : letI : Algebra (FractionRing K[X]) (LaurentSeries K) := rationalLaurent.toAlgebra
      AlgebraicIndependent (FractionRing K[X]) (HahnSeries.ofPowerSeries ℤ K ∘ g)) :
    AlgebraicIndependent K[X] g := by
  let _ : Algebra (FractionRing K[X]) (LaurentSeries K) := rationalLaurent.toAlgebra
  apply AlgebraicIndependent.of_ringHom_of_comp_eq
    (algebraMap K[X] (FractionRing K[X])) (HahnSeries.ofPowerSeries ℤ K) ind
    (IsFractionRing.injective K[X] (FractionRing K[X]))
  apply RingHom.ext
  intro p
  change rationalLaurent (algebraMap K[X] (FractionRing K[X]) p) =
    HahnSeries.ofPowerSeries ℤ K (algebraMap K[X] (PowerSeries K) p)
  rw [rationalLaurent,IsFractionRing.lift_algebraMap,PowerSeries.algebraMap_apply' K,
    Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
  rfl

theorem extendRational (g : J → PowerSeries K) (ind : AlgebraicIndependent K[X] g) :
    letI : Algebra (FractionRing L[X]) (LaurentSeries L) := rationalLaurent.toAlgebra
    AlgebraicIndependent (FractionRing L[X])
      (HahnSeries.ofPowerSeries ℤ L ∘ extend ∘ g) := by
  have h := independent (L := L) _ (withVariable g ind)
  have he : (extend : PowerSeries K →+* PowerSeries L) ∘ Sum.elim g (fun _ : Unit => z) =
      Sum.elim (extend ∘ g) (fun _ : Unit => PowerSeries.X) := by
    funext j
    cases j <;> simp
  rw [he] at h
  exact overRational _ (polynomialIndependent _ h)

end I4Base.CoeffExtension

namespace I4Base.Functional
open MvPolynomial
open scoped Polynomial
variable {K L I J : Type} [Field K] [Field L] [Algebra K L]

abbrev Rat (L : Type) [Field L] := FractionRing L[X]
abbrev polyMap : K[X] →+* Rat L :=
  (algebraMap L[X] (Rat L)).comp (Polynomial.mapRingHom (algebraMap K L))
abbrev constMap : K →+* Rat L :=
  polyMap.comp Polynomial.C

def regularMap (e : K →+* ℂ) : Disc.Regular e →+* Rat L :=
  IsLocalization.lift (M := Disc.denominators e) (g := polyMap)
    (fun p => isUnit_iff_ne_zero.mpr (fun z => Disc.atZero e p (by
      have inj := (IsFractionRing.injective L[X] (Rat L)).comp
        (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective)
      have h := inj (z.trans (map_zero polyMap).symm)
      simp [h])))

def formalMap : PowerSeries K →+* LaurentSeries L :=
  (HahnSeries.ofPowerSeries ℤ L).comp CoeffExtension.extend

theorem mapsAgree (e : K →+* ℂ) :
    (formalMap (K := K) (L := L)).comp (Disc.series e).toRingHom =
      CoeffExtension.rationalLaurent.comp (regularMap e : Disc.Regular e →+* Rat L) := by
  apply IsLocalization.ringHom_ext (M := Disc.denominators e)
  apply Polynomial.ringHom_ext
  · intro a
    change formalMap (Disc.series e (algebraMap K[X] (Disc.Regular e) (Polynomial.C a))) =
      CoeffExtension.rationalLaurent (regularMap e (algebraMap K[X] (Disc.Regular e) (Polynomial.C a)))
    rw [Disc.series_poly,regularMap,IsLocalization.lift_eq]
    simp [formalMap, CoeffExtension.extend, CoeffExtension.rationalLaurent,
      CoeffExtension.polynomialLaurent,polyMap,Polynomial.mapRingHom]
  · change formalMap (Disc.series e (algebraMap K[X] (Disc.Regular e) Polynomial.X)) =
      CoeffExtension.rationalLaurent (regularMap e (algebraMap K[X] (Disc.Regular e) Polynomial.X))
    rw [Disc.series_poly,regularMap,IsLocalization.lift_eq]
    simp [formalMap, CoeffExtension.extend, CoeffExtension.rationalLaurent,
      CoeffExtension.polynomialLaurent,polyMap,Polynomial.mapRingHom]

def regularAlg (e : K →+* ℂ) :
    letI : Algebra K (Rat L) := (constMap (K := K) (L := L)).toAlgebra
    Disc.Regular e →ₐ[K] Rat L := by
  let _ : Algebra K (Rat L) := (constMap (K := K) (L := L)).toAlgebra
  exact ⟨regularMap e, fun k => by
    change regularMap e (algebraMap K[X] (Disc.Regular e) (Polynomial.C k)) = _
    exact IsLocalization.lift_eq _ _⟩

theorem rationalIdeal [Fintype I] [Fintype J] (e : K →+* ℂ) {R : Submodule K (PowerSeries K)}
    {f : I → PowerSeries K} (B : Disc.Presentation e R f J)
    (ind : AlgebraicIndependent K[X] (f ∘ B.a)) :
    letI : Algebra (Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
    letI : Algebra K (Rat L) := (constMap (K := K) (L := L)).toAlgebra
    RingHom.ker (aeval ((formalMap (K := K) (L := L)) ∘ f)).toRingHom =
      Ideal.span (forms B.M ((regularMap e : Disc.Regular e →+* Rat L) ∘ B.r)) := by
  let _ : Algebra (Rat L) (LaurentSeries L) := CoeffExtension.rationalLaurent.toAlgebra
  let _ : Algebra K (Rat L) := (constMap (K := K) (L := L)).toAlgebra
  have hm (r : Disc.Regular e) :
      formalMap (K := K) (L := L) (Disc.series e r) =
        CoeffExtension.rationalLaurent (K := L) (regularMap (L := L) e r) :=
    RingHom.congr_fun (mapsAgree (K := K) (L := L) e) r
  have hc (c : K) :
      formalMap (K := K) (L := L) (algebraMap K (PowerSeries K) c) =
        CoeffExtension.rationalLaurent (K := L) (constMap (L := L) c) := by
    have rr := hm (algebraMap K[X] (Disc.Regular e) (Polynomial.C c))
    rw [Disc.series_poly,regularMap,IsLocalization.lift_eq,Polynomial.coe_C] at rr
    simpa only [PowerSeries.algebraMap_apply,Algebra.algebraMap_self_apply,constMap,RingHom.comp_apply] using rr
  have hgi : AlgebraicIndependent (Rat L) (fun j => (formalMap (K := K) (L := L)) (f (B.a j))) :=
    CoeffExtension.extendRational (f ∘ B.a) ind
  exact presentationIdeal (k := K) (L := Rat L) (E := LaurentSeries L) e B
    (regularAlg (L := L) e) (formalMap (K := K) (L := L)) hc hm hgi
end I4Base.Functional
