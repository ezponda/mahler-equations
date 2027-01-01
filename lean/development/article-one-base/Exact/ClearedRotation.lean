import Exact.SlowSpace

/-! A common polynomial multiplier is used on every coefficient.
Only the slow multiplier enters the test for nonvanishing. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {Y I : Type} {y : Y → Series} {x : I → Series} {h H d e n p : ℕ} {u v D : Series}

def clearsAt (g : Rot p) (x : I → Series) (h : ℕ) (D : Series) :=
  D ≠ 0 ∧ shortZ h D ∧ ∀ i, shortZ h (D * increment (x i) g)

theorem clearProduct [Fintype I] (w : I → Series) (a : D ∈ slowSpace y h 0)
    (b : ∀ i, D*w i ∈ slowSpace y h e) (m : I →₀ ℕ) (t : m.degree ≤ n) :
    D^n * powers w m ∈ slowSpace y (h*n) (e*n) := by
  induction n generalizing m with
  | zero =>
    have z : m = 0 := by
      by_contra v
      obtain ⟨i,r,rfl⟩ := splitExponent v
      simp only [map_add,Finsupp.degree_single] at t
      omega
    simpa [z,powers] using (slowPow a 0)
  | succ n ih =>
    by_cases v : m = 0
    · simpa [v,powers] using slowRaise (slowPow a (n+1)) le_rfl (by simp : 0*(n+1) ≤ e*(n+1))
    obtain ⟨i,r,rfl⟩ := splitExponent v
    rw [map_add,Finsupp.degree_single] at t
    have pe : powers w (fun j => Finsupp.single i 1 j) = w i := by
      rw [powers,prod_eq_single i]
      · simp
      · intro j _ ne; simp [Finsupp.single_eq_of_ne ne]
      · simp
    rw [show (⇑(r+Finsupp.single i 1 : I →₀ ℕ)) = (⇑r + fun j => Finsupp.single i 1 j) from rfl,
      powersAdd,pe,pow_succ,mul_mul_mul_comm,Nat.mul_succ,Nat.mul_succ]
    exact slowMul (ih r (by omega)) (b i)

theorem rotateSlow [Fintype Y] (g : Rot p) (c : clearsAt g y H D) (a : u ∈ slowSpace y h d) :
    D^d * rotate g u ∈ slowSpace y (h+H*d) d := by
  obtain ⟨P,deg,rfl⟩ := a
  rw [testExpansion,map_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro m hm
  obtain ⟨le,t⟩ := deg m hm
  rw [Finsupp.degree_eq_sum,Fintype.sum_option] at t
  have sm : m.some.degree ≤ d := by
    rw [Finsupp.degree_eq_sum]
    change (∑ i : Y, m (some i)) ≤ d
    omega
  have shift : ∀ i, D * rotate g (y i) ∈ slowSpace y H 1 := by
    intro i
    have base : y i ∈ slowSpace y 0 1 := ⟨_,degreesVariable i,by rw [aeval_X];rfl⟩
    have z := slowMul (shortSlow c.2.1 y) base
    rw [Nat.add_zero,zero_add] at z
    have v := slowRaise (shortSlow (c.2.2 i) y) le_rfl (by decide : 0 ≤ 1)
    rw [increment,mul_sub] at v
    simpa only [sub_add_cancel] using (slowSpace y H 1).add_mem v z
  have cp := clearProduct (fun i => rotate g (y i)) (shortSlow c.2.1 y) shift m.some sm
  rw [one_mul] at cp
  have z : (rootVal p g ^ m none) • (PowerSeries.X ^ m none : Series) ∈ slowSpace y h 0 := by
    apply Submodule.smul_mem
    exact shortSlow ⟨Polynomial.X ^ m none,by simpa,by simp⟩ y
  have e := slowMul z cp
  rw [zero_add] at e
  rw [map_smul,mul_smul_comm]
  apply Submodule.smul_mem
  change _ * PowerSeries.rescale (rootVal p g) (_ * _) ∈ _
  rw [map_mul,map_pow,PowerSeries.rescale_X,mul_pow,powers,map_prod,mul_left_comm]
  simpa only [PowerSeries.smul_eq_C_mul,map_pow,powers,rotate,LinearMap.coe_mk,AddHom.coe_mk] using! e

def priced (y : Y → Series) (h d : ℕ) (P : GermPoly I) :=
  ∀ m, P.coeff m ∈ slowSpace y h d

theorem pricedDeriv {P : GermPoly I} (a : priced y h d P) (i : I) :
    priced y h d (pderiv i P) := by
  intro m
  rw [coeff_pderiv,← Nat.cast_succ,mul_comm,← nsmul_eq_mul]
  exact (slowSpace y h d).nsmul_mem (a _) _

theorem twistZero (g : Rot p) (x : I → Series) (P : GermPoly I) :
    (twist g x P).coeff 0 = eval (fun i => increment (x i) g) (MvPolynomial.map (PowerSeries.rescale (rootVal p g)) P) := by
  rw [← constantCoeff_eq]
  induction P using MvPolynomial.induction_on with
  | C a => rw [twistC,constantCoeff_C,map_C,eval_C];rfl
  | add P Q a b => rw [map_add,map_add,map_add,map_add,a,b]
  | mul_X P i a =>
    rw [map_mul,map_mul,map_mul,map_mul,twistX,map_add,constantCoeff_X,constantCoeff_C,zero_add,
      map_X,eval_X,a]
    rfl
end ArticleI
