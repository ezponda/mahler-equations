import ArticleOne.BMultiple
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype J] {m d L u : ℕ} {α : K}

theorem multiple_inj (hm : 0 < m) (ha : InDisc α) (hd : 0 < d) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    {A : I → J → K} (li : LinearIndependent K A) (B : I → Polynomial K)
    (V : MvPolynomial J (Polynomial K)) (short : ∀ s, (V.coeff s).natDegree < m)
    (z : ∀ r : K, r^m = α → fiber r (multiple P A B d L u * V) = 0) : V = 0 := by
  refine affine_fibers hm ha _ _ A li (fun r k => (B k).eval r / (1-r^L))
    hp u hd hl ?_ short z
  intro r hr
  exact fiber_multiple P A B d deg r (q_nonzero (root_disc hm ha hr) hl)

theorem multiple_zero (hm : 0 < m) (ha : InDisc α) (hl : 0 < L)
    {P : MvPolynomial I K} (deg : P.totalDegree ≤ u) (A : I → J → K) (B : I → Polynomial K)
    (r : K) (hr : r^m = α) (y : J → ℂ) (x : I → ℂ)
    (eq : ∀ i, x i = embed ((B i).eval r / (1-r^L)) + ∑ j, embed (A i j)*y j)
    (rel : P.eval₂ embed x = 0) :
    (fiber r (multiple P A B d L u)).eval₂ embed y = 0 := by
  rw [fiber_multiple P A B d deg r (q_nonzero (root_disc hm ha hr) hl)]
  let f := affine A (fun k => (B k).eval r / (1-r^L))
  have E : (eval₂Hom embed y).comp (bind₁ f).toRingHom = eval₂Hom embed x := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    intro i
    simp [f,affine,eq]
  change eval₂Hom embed y (_ * bind₁ f P) = 0
  rw [map_mul,show eval₂Hom embed y (bind₁ f P) = 0 from
    (DFunLike.congr_fun E P).trans rel,mul_zero]
end I6B
