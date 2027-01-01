import ArticleOne.I4ContactoFactors
import Exact.SectionBezout
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]
lemma resFlat {R : Type} [CommRing R] [IsDomain R] (P Q A B : Polynomial R)
    (r : R) (nr : r ≠ 0) (bez : A*P+B*Q = Polynomial.C r) :
    P.resultant Q ≠ 0 := by
  let F := FractionRing R
  let φ := algebraMap R F
  have inj : Function.Injective φ := IsFractionRing.injective R F
  have nz : φ r ≠ 0 := (map_ne_zero_iff φ inj).mpr nr
  have e := congrArg (Polynomial.mapRingHom φ) bez
  rw [map_add,map_mul,map_mul] at e
  simp only [Polynomial.coe_mapRingHom,Polynomial.map_C] at e
  have cp : IsCoprime (Polynomial.map φ P) (Polynomial.map φ Q) := by
    refine ⟨Polynomial.C (φ r)⁻¹ * Polynomial.map φ A,
      Polynomial.C (φ r)⁻¹ * Polynomial.map φ B,?_⟩
    rw [mul_assoc,mul_assoc,← mul_add,e,← map_mul,inv_mul_cancel₀ nz,map_one]
  have z := Polynomial.resultant_ne_zero _ _ cp
  rw [Polynomial.natDegree_map_eq_of_injective inj,Polynomial.natDegree_map_eq_of_injective inj,
    Polynomial.resultant_map_map] at z
  exact (map_ne_zero_iff φ inj).mp z

lemma leastResultant (x : S) (P Q : MvPolynomial S K) (sec : X x ∣ 1-P)
    (least : ∀ B, P ∣ B*Q → P ∣ B) :
    Polynomial.resultant (splitX x K P) (splitX x K Q) ≠ 0 := by
  let J := Ideal.span ({P,Q} : Set (MvPolynomial S K))
  let l : Labels := {none}
  obtain ⟨G,hg,nz,flat⟩ := sectionBezout x sec (A := fun (_ : Unit) (_ : l) => Q)
    (fun B h => least B (h () ⟨none,by simp [l]⟩)) J
    (Ideal.subset_span (by simp)) (fun _ _ => Ideal.subset_span (by simp))
  obtain ⟨A,B,e⟩ := Ideal.mem_span_pair.mp hg
  let s := splitX x K
  have z : (s G).natDegree = 0 := by
    rw [splitDeg]
    exact Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun b hb => (flat b hb).le)
  have f := Polynomial.eq_C_of_natDegree_eq_zero z
  have n : (s G).coeff 0 ≠ 0 := by
    intro h
    rw [h,map_zero] at f
    exact (map_ne_zero_iff _ s.injective).mpr nz f
  apply resFlat _ _ (s A) (s B) _ n
  rw [← map_mul,← map_mul,← map_add,e]
  exact f
