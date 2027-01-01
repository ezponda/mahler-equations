import ArticleOne.BAnalyticEval
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D k B : ℕ}

def latticeSeries (f : Series) := ∀ n, PowerSeries.coeff n f ∈ (Int.castRingHom K).range

theorem test_integral (v : Fin k → Weight S M b D) (int : ∀ i, Integral (v i))
    (Q : ZPoly (Fin k)) (bd : ∀ s n, smallInt B ((Q.coeff s).coeff n)) :
    latticeSeries (testSeries v Q) := by
  let R := (Int.castRingHom K).range
  have E : ∃ U : MvPolynomial (Fin k) (Polynomial ℤ),
      MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom K)) U = Q := by
    choose z hz _ using bd
    let P (s : Fin k →₀ ℕ) := ∑ n ∈ Finset.range ((Q.coeff s).natDegree+1),
      Polynomial.C (z s n)*Polynomial.X^n
    refine ⟨∑ s ∈ Q.support, MvPolynomial.monomial s (P s),?_⟩
    rw [map_sum]
    conv => rhs; rw [Q.as_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [MvPolynomial.map_monomial]
    congr 1
    unfold P
    rw [map_sum]
    simp only [map_mul,map_pow,Polynomial.coe_mapRingHom,Polynomial.map_C,Polynomial.map_X,
      Int.coe_castRingHom,hz]
    exact (Polynomial.as_sum_range_C_mul_X_pow _).symm
  obtain ⟨U,rfl⟩ := E
  clear bd
  unfold testSeries
  induction U using MvPolynomial.induction_on with
  | C P =>
    rw [MvPolynomial.map_C,MvPolynomial.map_C,MvPolynomial.eval_C]
    intro n
    change PowerSeries.coeff n ((P.map (Int.castRingHom K) : Polynomial K) : Series) ∈ R
    rw [Polynomial.coeff_coe,Polynomial.coeff_map]
    exact ⟨_,rfl⟩
  | add P Q hp hq =>
    rw [map_add,map_add,map_add]
    intro n
    rw [map_add]
    exact R.add_mem (hp _) (hq _)
  | mul_X P i hp =>
    rw [map_mul,map_mul,map_mul,MvPolynomial.map_X,MvPolynomial.map_X,MvPolynomial.eval_X]
    intro n
    rw [PowerSeries.coeff_mul]
    apply R.sum_mem
    intro x _
    apply R.mul_mem (hp _)
    obtain ⟨z,hz⟩ := int i x.2
    exact ⟨z,by simp [series,hz]⟩

theorem int_norm {f : Series} (int : latticeSeries f) {n : ℕ}
    (ne : PowerSeries.coeff n f ≠ 0) : 1 ≤ ‖embed (PowerSeries.coeff n f)‖ := by
  obtain ⟨z,hz⟩ := int n
  change (z : K) = _ at hz
  rw [← hz,map_intCast,Complex.norm_intCast]
  have h : z ≠ 0 := by intro e; exact ne (by rw [← hz,e,Int.cast_zero])
  exact_mod_cast (show (1 : ℤ) ≤ |z| from Int.one_le_abs h)
end I6B
