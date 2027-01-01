import ArticleOne.BCommon
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {A : Type} [CommRing A] [Algebra K A]
variable {a k r d h : ℕ}

abbrev Blocks (a r k : ℕ) := Fin k → MvPolynomial (Fin r) (Common a)

def equation (z : A) (y : Fin a → A) (x : Fin r → A) :=
  eval₂Hom (applyCommon z y).toRingHom x

def degrees (P : Blocks a r k) (h d : ℕ) :=
  (∀ i, 0 < (P i).totalDegree ∧ (P i).totalDegree ≤ d) ∧
  ∀ i s, s ∈ (P i).support → Good h d ((P i).coeff s)

set_option maxHeartbeats 1000000 in
theorem simultaneous_zero (P : Blocks a r k) (hr : 0 < r) (hk : k = 2*(a+r))
    (deg : degrees P h d) (base : Fin k)
    (z : A) (y : Fin a → A) (x : Fin k → Fin r → A)
    (eq : ∀ i, equation z y (x i) (P i) = 0) :
    ∃ (D : Common a) (B : Common (L r k)), D ≠ 0 ∧ B ≠ 0 ∧
      Good (k*ell r k d*h) (k*ell r k d*d) D ∧ Good (k*ell r k d*h) (ell r k d) B ∧
      applyCommon z y D * applyCommon z (diff base x) B = 0 := by
  let j : Fin r := ⟨0,hr⟩
  have hd := (deg.1 base).1.trans_le (deg.1 base).2
  have nz (i) : P i ≠ 0 := by
    intro e
    have H := (deg.1 i).1
    simp [e] at H
  obtain ⟨v,p,n⟩ := direction (k := k) (r := r) (R := Common a) (fun i => P i) j nz
  obtain ⟨V,zv,yv,X,lin⟩ := coords z y x v j p
  let c := fun i => lead (R := Common a) v (P i)
  let f := applyCommon z y
  have pre (i) : f (c i) ∈ box V h d 0 0 ∧
      f (c i)*V.u i^(P i).totalDegree ∈ box V h d (P i).totalDegree ((P i).totalDegree-1) := by
    apply prepare (V := V) (R := Common a) f (P i) v i (x i) (X i) (lin i) _ (eq i)
    intro s hs
    have H := (deg.2 i s hs).boxed V
    rwa [zv,yv] at H
  have hx (t) : diff base x t ∈ box V 0 0 1 1 := Submodule.sub_mem _ (X _ _) (X _ _)
  obtain ⟨B,bn,bd,bz,H⟩ := prepared V (diff base x) hr hd hk hx (fun i => f (c i))
    (fun i => (pre i).1) (fun i => ⟨_,(deg.1 i).1,(deg.1 i).2,(pre i).2⟩)
  let D := (∏ i, c i)^ell r k d
  refine ⟨D,B,pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr (fun i _ => n i)),bn,?_,⟨bd,bz⟩,?_⟩
  · have H' := (good_prod c (fun i => good_lead v (P i) (deg.2 i)) Finset.univ).pow (ell r k d)
    rw [Finset.card_univ,Fintype.card_fin,show k*h*ell r k d=k*ell r k d*h by ring,
      show k*d*ell r k d=k*ell r k d*d by ring] at H'
    exact H'
  rw [zv] at H
  unfold D
  rw [map_pow,map_prod]
  exact H

variable {A' : Type} [CommRing A'] [Algebra K A']

theorem transport (f : A →ₐ[K] A') (z : A) (y : Fin a → A) (P : Common a) :
    f (applyCommon z y P) = applyCommon (f z) (f ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    change f (eval₂Hom _ _ (C p)) = eval₂Hom _ _ (C p)
    rw [eval₂Hom_C,eval₂Hom_C]
    change f (Polynomial.aeval z p) = Polynomial.aeval (f z) p
    rw [p.as_sum_range_C_mul_X_pow]
    simp
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,hp]
    congr 1
    change f (eval₂Hom _ _ (X i)) = eval₂Hom _ _ (X i)
    simp

theorem simultaneous (P : Blocks a r k) (hr : 0 < r) (hk : k = 2*(a+r))
    (deg : degrees P h d) (base : Fin k)
    (z : A) (y : Fin a → A) (x : Fin k → Fin r → A) :
    ∃ (D : Common a) (B : Common (L r k)), D ≠ 0 ∧ B ≠ 0 ∧
      Good (k*ell r k d*h) (k*ell r k d*d) D ∧ Good (k*ell r k d*h) (ell r k d) B ∧
      applyCommon z y D * applyCommon z (diff base x) B ∈
        Ideal.span (Set.range (fun i => equation z y (x i) (P i))) := by
  let J := Ideal.span (Set.range (fun i => equation z y (x i) (P i)))
  let f := Ideal.Quotient.mkₐ K J
  have eq (i) : equation (f z) (f ∘ y) (f ∘ x i) (P i) = 0 := by
    have H : f (equation z y (x i) (P i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
    change (f.toRingHom.comp (equation z y (x i))) (P i) = 0 at H
    unfold equation at H ⊢
    rw [comp_eval₂Hom] at H
    have E : f.toRingHom.comp (applyCommon z y).toRingHom =
        (applyCommon (f z) (f ∘ y)).toRingHom := RingHom.ext (transport f z y)
    rw [E] at H
    exact H
  obtain ⟨D,B,dn,bn,db,bb,H⟩ :=
    simultaneous_zero P hr hk deg base (f z) (f ∘ y) (fun i => f ∘ x i) eq
  refine ⟨D,B,dn,bn,db,bb,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change f (_ * _) = 0
  rw [map_mul,transport,transport]
  have F : f ∘ diff base x = diff base (fun i => f ∘ x i) := by
    funext t
    simp [diff]
  rw [F]
  exact H
end I6B.Elim
