import ArticleOne.I4DispersaMatrix
noncomputable section
namespace I4Dispersa
open Finset
open Matrix
variable {k ι R J : Type} [Field k] [CommRing R] [Fintype J] {N M H c U d g b : ℕ}

def integralMat (M : ℕ) (v : Fin N → ι → R) (t : J → ℕ) (e : J → ι →₀ ℕ) :
    Matrix (Fin (M+1)) J R :=
  Matrix.of fun i j => ((∏ a ∈ (e j).support,
    (∑ n, Polynomial.C (v n a) * Polynomial.X^n.val)^(e j a)) *
      Polynomial.X^(t j)).coeff i.val

theorem transport (M : ℕ) (v : Fin N → ι → R) (t : J → ℕ) (e : J → ι →₀ ℕ)
    (f : R →+* k) : (integralMat M v t e).map f =
      mat M (fun n a => f (v n a)) t e := by
  ext i j
  simp only [integralMat,Matrix.map_apply,Matrix.of_apply,← Polynomial.coeff_map]
  simp [-MvPolynomial.prod_X_pow_eq_monomial,mat,column,MvPolynomial.monomial_eq,Finsupp.prod,truncG,
    Polynomial.map_prod,Polynomial.map_sum]

theorem contactMatrix (v : Fin N → ι → R) (t : J → ℕ) (e : J → ι →₀ ℕ)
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
    (z : J → ℂ) (hz : z ≠ 0) :
    ∃ i, (mat M (fun n a => emb (v n a)) t e *ᵥ z) i ≠ 0 := by
  rw [← transport]
  refine sparseContact (integralMat M v t e) red onto emb faith hg hc
    (fun n a => red (v n a)) span top gap margin bands p hp lt size ?_ z hz
  intro u hu
  rw [transport]
  exact decompose _ t e inj bounds u hu
end I4Dispersa
