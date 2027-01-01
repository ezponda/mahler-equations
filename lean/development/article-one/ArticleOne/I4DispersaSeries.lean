import ArticleOne.I4DispersaContact
noncomputable section
namespace I4Dispersa
open Finset
open PowerSeries Matrix
variable {ι J : Type} [Fintype J] {N M : ℕ}

def Agree (N : ℕ) (f : PowerSeries ℂ) (P : Polynomial ℂ) :=
  ∀ i < N, coeff i f = P.coeff i

theorem agreeMul {f g : PowerSeries ℂ} {P Q : Polynomial ℂ}
    (h : Agree N f P) (k : Agree N g Q) : Agree N (f*g) (P*Q) := by
  intro i hi
  rw [coeff_mul,Polynomial.coeff_mul]
  apply sum_congr rfl
  intro p hp
  have e := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h _ (by omega),k _ (by omega)]

theorem agreePow {f : PowerSeries ℂ} {P : Polynomial ℂ}
    (h : Agree N f P) (n : ℕ) : Agree N (f^n) (P^n) := by
  induction n with
  | zero => intro i _; simp [coeff_one,Polynomial.coeff_one]
  | succ n ih => rw [pow_succ,pow_succ]; exact agreeMul ih h

theorem agreeProd (S : Finset ι) (G : ι → PowerSeries ℂ) (P : ι → Polynomial ℂ)
    (h : ∀ a, Agree N (G a) (P a)) :
    Agree N (∏ a ∈ S, G a) (∏ a ∈ S, P a) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro i _; simp [coeff_one,Polynomial.coeff_one]
  | @insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact agreeMul (h a) ih

theorem agreeTrunc (G : ι → PowerSeries ℂ) (v : Fin N → ι → ℂ)
    (hv : ∀ (n : Fin N) a, coeff n.val (G a) = v n a) (a : ι) : Agree N (G a) (truncG v a) := by
  intro i hi
  rw [truncG,Polynomial.finsetSum_coeff,sum_eq_single (⟨i,hi⟩ : Fin N)]
  · simpa [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial] using hv ⟨i,hi⟩ a
  · intro j _ ne
    have e : j.val ≠ i := fun h => ne (Fin.ext h)
    simp [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial,e]
  · simp

def auxiliary (G : ι → PowerSeries ℂ) (t : J → ℕ) (e : J → ι →₀ ℕ) (z : J → ℂ) :=
  ∑ j, z j • ((∏ a ∈ (e j).support, G a ^ e j a) * X^t j)

theorem agreeAux (G : ι → PowerSeries ℂ) (v : Fin N → ι → ℂ)
    (hv : ∀ (n : Fin N) a, coeff n.val (G a) = v n a) (t : J → ℕ) (e : J → ι →₀ ℕ) (z : J → ℂ)
    (cut : M < N) (i : Fin (M+1)) :
    coeff i.val (auxiliary G t e z) = (mat M v t e *ᵥ z) i := by
  rw [auxiliary,map_sum]
  apply sum_congr rfl
  intro j _
  have x : Agree N (X^t j) (Polynomial.X^t j) := by
    intro n _
    rw [← Polynomial.coeff_coe,Polynomial.coe_pow,Polynomial.coe_X]
  have h := agreeMul (agreeProd (e j).support _ _ (fun a =>
    agreePow (agreeTrunc G v hv a) (e j a))) x i.val (by omega)
  rw [map_smul,h]
  simp [-MvPolynomial.prod_X_pow_eq_monomial,mat,column,MvPolynomial.monomial_eq,
    Finsupp.prod,mul_comm]
variable {R k : Type} [CommRing R] [Field k] {H c d g U b : ℕ}
theorem seriesContact (v : Fin N → ι → R) (t : J → ℕ) (e : J → ι →₀ ℕ)
    (inj : Function.Injective fun j => (t j,e j))
    (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ d)
    (red : R →+* k) (onto : Function.Surjective red)
    (emb : R →+* ℂ) (faith : Function.Injective emb)
    (hg : 1 ≤ g) (hc : g*(d+1) ≤ c)
    (span : ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 → ∃ n, L (fun a => red (v n a)) ≠ 0)
    (top : H+d*U ≤ M)
    (gap : ∀ x y : Fin N, (fun a => red (v x a)) ≠ 0 → (fun a => red (v y a)) ≠ 0 →
      y.val < x.val → x.val ≤ g*(x.val-y.val))
    (margin : 2*(d+2)*d < b) (bands : Bands (fun n a => red (v n a)) H c U b)
    (p : ℕ) [CharP k p] (hp : p.Prime) (lt : d < p) (size : (d : Cardinal) ≤ Cardinal.mk k)
    (G : ι → PowerSeries ℂ) (cut : M < N)
    (hv : ∀ (n : Fin N) a, coeff n.val (G a) = emb (v n a))
    (z : J → ℂ) (hz : z ≠ 0) :
    ∃ i ≤ M, coeff i (auxiliary G t e z) ≠ 0 := by
  obtain ⟨i,hi⟩ := contactMatrix v t e inj bounds red onto emb faith hg hc span top gap
    margin bands p hp lt size z hz
  exact ⟨i.val,Nat.le_of_lt_succ i.isLt,by rw [agreeAux G _ hv t e z cut i]; exact hi⟩
end I4Dispersa
