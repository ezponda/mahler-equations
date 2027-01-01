import Exact.RegularCoefficients

/-! Rotating a polynomial over the ring of regular rational germs. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {I : Type} {p : ℕ}
abbrev GermPoly (I : Type) := MvPolynomial I Series

def regularPoly (P : GermPoly I) := ∀ a, P.coeff a ∈ rational

variable {P Q : GermPoly I} {u : Series}
theorem regularConst (a : u ∈ rational) : regularPoly (C u : GermPoly I) := by
  intro v
  rw [coeff_C]
  split
  · exact a
  exact rational.zero_mem

theorem regularX (i : I) : regularPoly (X i : GermPoly I) := by
  intro v
  rw [coeff_X]
  split
  · simpa using polyRational 1
  exact rational.zero_mem

theorem regularMul (a : regularPoly P) (b : regularPoly Q) : regularPoly (P*Q) := by
  intro v
  rw [coeff_mul]
  exact rational.sum_mem fun j _ => rationalProduct (a _) (b _)

theorem regularSub (a : regularPoly P) (b : regularPoly Q) : regularPoly (P-Q) := by
  intro v
  rw [coeff_sub]
  exact rational.sub_mem (a _) (b _)

theorem regularAdd (a : regularPoly P) (b : regularPoly Q) : regularPoly (P+Q) := by
  intro v
  rw [MvPolynomial.coeff_add]
  exact rational.add_mem (a _) (b _)

theorem regularDeriv (i : I) (a : regularPoly P) : regularPoly (pderiv i P) := by
  intro v
  rw [coeff_pderiv,← Nat.cast_succ,mul_comm,← nsmul_eq_mul]
  exact rational.nsmul_mem (a _) _

theorem regularProd {J : Type} (s : Finset J) (f : J → GermPoly I) (h : ∀ i, regularPoly (f i)) :
    regularPoly (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,← map_one (C (σ:=I) (R:=Series))]
    exact regularConst (by simpa using polyRational 1)
  | @insert a s ne ih => rw [prod_insert ne];exact regularMul (h a) ih

theorem regularPow (a : regularPoly P) (n : ℕ) : regularPoly (P^n) := by
  induction n with
  | zero =>
    rw [pow_zero,← map_one (C (σ:=I) (R:=Series))]
    exact regularConst (by simpa using polyRational 1)
  | succ n ih => rw [pow_succ];exact regularMul ih a

def twist (g : Rot p) (y : I → Series) : GermPoly I →+* GermPoly I :=
  eval₂Hom (C.comp (PowerSeries.rescale (rootVal p g)))
    (fun i => X i + C (rotate g (y i) - y i))

theorem twistC (g : Rot p) (y : I → Series) (u : Series) :
    twist g y (C u) = C (rotate g u) := by
  simp [twist,rotate]

theorem twistX (g : Rot p) (y : I → Series) (i : I) :
    twist g y (X i) = X i + C (rotate g (y i) - y i) := by simp [twist]

theorem twistRegular (g : Rot p) {y : I → Series} (fix : ∀ i, y i ∈ fixedMod p)
    (a : regularPoly P) : regularPoly (twist g y P) := by
  rw [P.as_sum,map_sum]
  intro v
  rw [coeff_sum]
  apply rational.sum_mem
  intro i _
  rw [monomial_eq,map_mul,twistC,Finsupp.prod,map_prod]
  apply regularMul (regularConst (rotateRational g (a i))) _ v
  apply regularProd
  intro j
  rw [map_pow,twistX]
  exact regularPow (regularAdd (regularX _) (regularConst (fix j g))) _

theorem twistValue (g : Rot p) (y : I → Series) (P : GermPoly I) :
    eval y (twist g y P) = rotate g (eval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [twistC,eval_C,eval_C]
  | add P Q a b => rw [map_add,map_add,map_add,map_add,a,b]
  | mul_X P i a =>
    rw [map_mul,map_mul,twistX,map_add,eval_X,eval_C,a,map_mul,eval_X,add_sub_cancel]
    exact (map_mul (PowerSeries.rescale (rootVal p g)) _ _).symm

theorem twistDeriv (g : Rot p) (y : I → Series) (P : GermPoly I) (i : I) :
    pderiv i (twist g y P) = twist g y (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [twistC,pderiv_C,pderiv_C,map_zero]
  | add P Q a b => rw [map_add,map_add,map_add,map_add,a,b]
  | mul_X P j a =>
    rw [map_mul,pderiv_mul,pderiv_mul,map_add,map_mul,map_mul,a,twistX,map_add,pderiv_C,
      add_zero,pderiv_X,Pi.single_apply]
    split <;> simp
end ArticleI
