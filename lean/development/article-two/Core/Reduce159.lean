import Core.Eval159
import Core.Degree159
import Core.Common156

namespace II159
open MvPolynomial

theorem polyB {K : Type} [Field K] (n : ℕ) (p : Polynomial K) :
    II122.bounded (toPoly K n) p.natDegree (MvPolynomial.C (p : PowerSeries K)) := by
  refine ⟨II156.embed n p, ?_, II156.degEmbed n p⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.coe_add,map_add]
  | monomial i a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, II156.embed,
      Polynomial.aeval_C,Polynomial.aeval_X]
    change toPoly K n (C a * X none ^ i) = _
    simp [toPoly]

theorem reduce {R K k : Type} [CommRing R] [Field K] [CharZero K] [Field k]
    {l n N B : ℕ} [Fact l.Prime] (f : R →+* K) (hf : Function.Injective f) (g : R →+* k)
    (z : WittVector l (MvPolynomial (Fin n) (PowerSeries R))) (D : Polynomial R)
    (a : D.natDegree ≤ B)
    (h : ∀ s < N, II122.bounded (toPoly K n) B (MvPolynomial.map (PowerSeries.map f)
      (MvPolynomial.C (D : PowerSeries R) * WittVector.ghostComponent s z))) :
    ∀ s < N, II122.bounded (toPoly k n) (B*l^N)
      (MvPolynomial.C (((D.map g)^ (l^N) : Polynomial k) : PowerSeries k) *
        (WittVector.map (MvPolynomial.map (PowerSeries.map g)) z).coeff s) := by
  intro s hs
  have E {L : Type} [Field L] (u : R →+* L) :
      MvPolynomial.map (PowerSeries.map u) (C (D : PowerSeries R) : MvPolynomial (Fin n) _) =
        C ((D.map u : Polynomial L) : PowerSeries L) := by
    rw [map_C]
    congr 1
    ext i
    simp
  rw [Polynomial.coe_pow,map_pow,← E g,WittVector.map_coeff,← map_pow,← map_mul]
  apply descend f hf
  rw [map_mul,map_pow,E,← WittVector.map_coeff]
  obtain ⟨P,e,b⟩ := polyB n (D.map f)
  rw [← e]
  apply II122.common _ _ _ (d := B) (e := 0)
    (b.trans (Polynomial.natDegree_map_le.trans a)) _ s hs
  intro i hi
  specialize h i hi
  rw [map_mul,E,← e] at h
  simp only [Nat.add_zero,II118.formula,II118.lowerSum,map_add,map_sum,map_mul,map_pow,map_natCast,
    WittVector.map_coeff] at h ⊢
  exact h

end II159
