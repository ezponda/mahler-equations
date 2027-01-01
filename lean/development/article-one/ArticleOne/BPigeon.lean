import ArticleOne.BCollision
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J T : Type} [Fintype J] {d L u : ℕ} {α : K}

theorem collision (ha : InDisc α) (hd : 0 < d) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    (m : T → ℕ) (hm : ∀ t, 0 < m t)
    (A : T → I → J → K) (li : ∀ t, LinearIndependent K (A t)) (B : T → I → Polynomial K)
    (q : T → K) (nq : ∀ t, q t ≠ 0)
    {X Y : Type} [Fintype X] [Fintype Y] (size : Fintype.card Y < Fintype.card X)
    (U : X → MvPolynomial J (Polynomial K)) (V : X → T → MvPolynomial J (Polynomial K))
    (inj : Function.Injective fun a => (U a,V a))
    (short : ∀ a t s, ((V a t).coeff s).natDegree < m t)
    (out : X → Y) (same : ∀ a b, out a = out b → ∀ t r, r^(m t) = α →
      C (q t) * fiber r (U a - U b) =
        fiber r (multiple P (A t) (B t) d L u * (V a t - V b t))) :
    ∃ a b, U a - U b ≠ 0 ∧ ∀ t r, r^(m t) = α → ∀ y : J → ℂ, ∀ x : I → ℂ,
      (∀ i, x i = embed ((B t i).eval r / (1-r^L)) + ∑ j, embed (A t i j)*y j) →
      P.eval₂ embed x = 0 → (fiber r (U a - U b)).eval₂ embed y = 0 := by
  obtain ⟨a,b,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt out size
  refine ⟨a,b,?_,?_⟩
  · intro z
    apply ne
    apply inj
    apply Prod.ext (sub_eq_zero.mp z)
    change V a = V b
    funext t
    apply sub_eq_zero.mp
    apply multiple_inj (hm t) ha hd hl hp deg (li t) (B t)
    · intro s
      rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
      exact (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt (short a t s) (short b t s))
    intro r hr
    rw [← same a b h t r hr,z,map_zero,mul_zero]
  intro t r hr y x eq rel
  have E := congrArg (eval₂Hom embed y) (same a b h t r hr)
  have Z := multiple_zero (d := d) (hm t) ha hl deg (A t) (B t) r hr y x eq rel
  change eval₂Hom embed y _ = 0 at Z
  rw [map_mul,eval₂Hom_C,map_mul (fiber r),map_mul,Z,zero_mul] at E
  exact (mul_eq_zero.mp E).resolve_left ((map_ne_zero_iff embed embed.injective).mpr (nq t))
end I6B
