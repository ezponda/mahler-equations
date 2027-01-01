import Core.Main159
noncomputable section
namespace II161
open MvPolynomial
variable {F : Type} [Field F] {n : ℕ}
def out (p : Fin n → MvPolynomial (Fin n) F) := Algebra.adjoin F (Set.range p)

theorem mask (p : Fin n → MvPolynomial (Fin n) F) (ok : Fin n → Prop) [DecidablePred ok]
    (h : ∀ i, ok i → IsIntegral (out p) (MvPolynomial.X i : MvPolynomial (Fin n) F))
    (Q : MvPolynomial (Fin n) F) :
    IsIntegral (out p) (MvPolynomial.aeval (R:=F) (fun i => if ok i then (MvPolynomial.X i : MvPolynomial (Fin n) F) else 0) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact isIntegral_algebraMap (x := algebraMap F (out p) a)
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul,aeval_X]
    apply hp.mul
    split
    · exact h i ‹_›
    · exact isIntegral_zero

private theorem aux {S : Type} [CommRing S] [Algebra F S] [Algebra.FiniteType F S]
    (f : S →ₐ[F] S) (h : Algebra.IsIntegral f.range S) : f.toRingHom.Finite := by
  have : Algebra.FiniteType f.range S := Algebra.FiniteType.of_restrictScalars_finiteType F _ _
  have g : (algebraMap f.range S).Finite :=
    RingHom.finite_algebraMap.mpr Algebra.IsIntegral.finite
  exact g.comp (RingHom.Finite.of_surjective f.rangeRestrict.toRingHom f.rangeRestrict_surjective)

theorem finite (p : Fin n → MvPolynomial (Fin n) F)
    (h : ∀ i, IsIntegral (out p) (MvPolynomial.X i : MvPolynomial (Fin n) F)) :
    (MvPolynomial.aeval (R:=F) p).toRingHom.Finite := by
  apply aux
  rw [← Algebra.adjoin_range_eq_range_aeval]
  constructor
  intro x
  have hq := mask p (fun _ => True) (fun i _ => h i) x
  simp at hq
  exact hq

end II161
