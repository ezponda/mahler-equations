import ArticleOne.BResidue
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {I J T : Type} [Fintype J] {d L u : ℕ} {α : K}

theorem joint_zeros (ha : InDisc α) (hd : 0 < d) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u)
    (m : T → ℕ) (hm : ∀ t, 0 < m t)
    (A : T → I → J → K) (li : ∀ t, LinearIndependent K (A t)) (B : T → I → Polynomial K)
    (q : T → K) (nq : ∀ t, q t ≠ 0)
    (a : I → ℕ → K) (v : J → ℕ → K) (x : I → ℂ)
    (vx : Values (fun i => PowerSeries.mk (a i)) α x) (rel : P.eval₂ embed x = 0)
    (rep : ∀ t i, Represents (PowerSeries.mk (fun n => liftSeq (m t) (a i) n -
      ∑ j, A t i j * v j n)) (B t i) (den L))
    {X : Type} [Fintype X] (U : X → MvPolynomial J (Polynomial K))
    (V : X → T → MvPolynomial J (Polynomial K))
    (inj : Function.Injective fun z => (U z,V z))
    (short : ∀ z t s, ((V z t).coeff s).natDegree < m t)
    (size : (Finset.univ.image (fun z t =>
      joint (m t) α (q t) (U z) (multiple P (A t) (B t) d L u) (V z t))).card < Fintype.card X) :
    ∃ z w, U z - U w ≠ 0 ∧ ∀ t r, r^(m t) = α → ∀ y : J → ℂ,
      Values (fun j => PowerSeries.mk (v j)) r y →
      (fiber r (U z - U w)).eval₂ embed y = 0 := by
  let f := fun z t => joint (m t) α (q t) (U z) (multiple P (A t) (B t) d L u) (V z t)
  let Y := Finset.univ.image f
  let out : X → ↥Y := fun z => ⟨f z,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have lt : Fintype.card ↥Y < Fintype.card X := by rwa [Fintype.card_coe]
  obtain ⟨z,w,ne,h⟩ := collision ha hd hl hp deg m hm A li B q nq lt U V inj short out
    (fun z w e t r hr => joint_eq hr _ _ _ _ _ _ (congrFun (congrArg Subtype.val e) t))
  exact ⟨z,w,ne,fun t r hr y vy =>
    h t r hr y x (band_values (hm t) ha hl hr a v x y vx vy (A t) (B t) (rep t)) rel⟩
end I6B
