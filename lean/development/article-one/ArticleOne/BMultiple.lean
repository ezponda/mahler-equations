import ArticleOne.BPreimage
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype J] {u L : ℕ}

def den (L : ℕ) : Polynomial K := 1 - Polynomial.X^L

def rowPoly (A : I → J → K) (B : I → Polynomial K) (d L : ℕ) (i : I) :
    MvPolynomial J (Polynomial K) :=
  C (Polynomial.C (d : K) * B i) +
    ∑ j, C (Polynomial.C ((d : K)*A i j) * den L) * X j

def multiple (P : MvPolynomial I K) (A : I → J → K) (B : I → Polynomial K) (d L u : ℕ) :
    MvPolynomial J (Polynomial K) :=
  ∑ s ∈ P.support, C (Polynomial.C (P.coeff s) *
    (Polynomial.C (d : K)*den L)^(u-s.degree)) *
      ∏ i ∈ s.support, rowPoly A B d L i ^ s i

theorem fiber_row (A : I → J → K) (B : I → Polynomial K) (d : ℕ) (i : I)
    (r : K) (nz : 1-r^L ≠ 0) :
    fiber r (rowPoly A B d L i) = C ((d : K)*(1-r^L)) *
      affine A (fun k => (B k).eval r / (1-r^L)) i := by
  simp only [fiber,rowPoly,affine,den,map_add,map_sum,map_mul,map_C,map_X,
    Polynomial.coe_evalRingHom,Polynomial.eval_C,Polynomial.eval_sub,
    Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X,mul_add,Finset.mul_sum]
  apply congrArg₂ (· + ·)
  · simp only [← map_mul]; apply congrArg C; field_simp
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc,← map_mul]
  apply congrArg (· * X j)
  simp only [← map_mul]
  apply congrArg C
  ring

theorem fiber_multiple (P : MvPolynomial I K) (A : I → J → K) (B : I → Polynomial K)
    (d : ℕ) (deg : P.totalDegree ≤ u) (r : K) (nz : 1-r^L ≠ 0) :
    fiber r (multiple P A B d L u) = C (((d : K)*(1-r^L))^u) *
      bind₁ (affine A (fun k => (B k).eval r / (1-r^L))) P := by
  let f := affine A (fun k => (B k).eval r / (1-r^L))
  change _ = _ * P.eval₂ C f
  rw [eval₂_eq,Finset.mul_sum,multiple,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have E : s.degree ≤ u := (le_totalDegree hs).trans deg
  simp only [map_mul,map_prod,map_pow,fiber_row A B d _ r nz,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  simp only [fiber,map_C,Polynomial.coe_evalRingHom,Polynomial.eval_C,den,
    Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X]
  unfold f
  have H : u-s.degree + ∑ i ∈ s.support, s i = u := Nat.sub_add_cancel E
  conv => rhs; lhs; rw [← H,pow_add]
  ring
end I6B
