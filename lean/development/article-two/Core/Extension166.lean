import Core.Def166

namespace II166
open MvPolynomial
variable {I J Z Ω : Type} [Field Ω] [Infinite Ω]

omit [Infinite Ω] in
theorem KDense.pull {f : (I → Ω) → (I → Ω)} (h : KDense f)
    (Q : (I → Ω) → Z → Ω) (pol : ∀ i, ∃ P : MvPolynomial I Ω, ∀ x, Q x i = eval x P)
    (P : MvPolynomial Z Ω)
    (van : ∀ x ∈ {y | ∃ n : ℕ, 0 < n ∧ f^[n] y = 0}, eval (Q x) P = 0)
    (x : I → Ω) : eval (Q x) P = 0 := by
  choose p hp using pol
  have E (u : I → Ω) : eval u (bind₁ p P) = eval (Q u) P := by
    change eval₂Hom (RingHom.id Ω) u (bind₁ p P) = _
    rw [eval₂Hom_bind₁]
    have eq : (fun i => eval u (p i)) = Q u := funext fun i => (hp i u).symm
    change eval (fun i => eval u (p i)) P = _
    rw [eq]
  rw [← E,h _ (fun u hu => (E u).trans (van u hu)),map_zero]

theorem extension (F : (Z → Ω) → (Z → Ω)) (f : (I → Ω) → (I → Ω))
    (g : (J → Ω) → (J → Ω)) (join : (I → Ω) → (J → Ω) → Z → Ω)
    (bij : Function.Bijective (Function.uncurry join))
    (pol : ∀ i, ∃ P : MvPolynomial (I ⊕ J) Ω, ∀ x y, join x y i = eval (Sum.elim x y) P)
    (zero : join 0 0 = 0)
    (lift : ∀ x y, ∃ z, F (join x z) = join (f x) y)
    (step : ∀ x y, ∃ z, ∀ b, F (join x (y+b)) = join (f x) (z+g b))
    (Fz : F 0 = 0) (gz : g 0 = 0) (hf : KDense f) (hg : KDense g) : KDense F := by
  let e := Equiv.ofBijective _ bij
  let p (z : Z → Ω) := (e.symm z).1
  have pr (x y) : p (join x y) = x := congrArg Prod.fst (e.symm_apply_apply (x,y))
  have L (w x) (h : f x = p w) : ∃ z, p z = x ∧ F z = w := by
    obtain ⟨⟨a,b⟩,rfl⟩ := bij.2 w
    change f x = p (join a b) at h
    rw [pr] at h
    obtain ⟨c,hc⟩ := lift x b
    rw [h] at hc
    exact ⟨_,pr x c,hc⟩
  have it (n : ℕ) (x y) : ∃ z, ∀ b, F^[n] (join x (y+b)) = join (f^[n] x) (z+g^[n] b) := by
    induction n with
    | zero => exact ⟨y,fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      obtain ⟨w,hw⟩ := step (f^[n] x) z
      exact ⟨w,fun b => by simp only [Function.iterate_succ_apply',hz,hw]⟩
  intro P van
  choose R hr using pol
  apply MvPolynomial.funext
  intro z
  rw [map_zero]
  obtain ⟨⟨x,y⟩,rfl⟩ := bij.2 z
  apply hf.pull (fun u => join u y) _ P _ x
  · intro i
    refine ⟨bind₁ (Sum.elim X (fun j => C (y j))) (R i),fun u => ?_⟩
    rw [hr]
    change _ = eval₂Hom (RingHom.id Ω) u _
    rw [eval₂Hom_bind₁]
    congr 2
    funext j
    cases j <;> simp
  rintro a ⟨n,hn,ha⟩
  obtain ⟨w,hw,fw⟩ := II164.liftKernel F f p (by rw [← zero,pr]) L n a ha
  obtain ⟨⟨c,d⟩,rfl⟩ := bij.2 w
  change p (join c d) = a at hw
  rw [pr] at hw
  subst c
  rw [show join a y = join a (d+(y-d)) by rw [add_sub_cancel]]
  apply hg.pull (fun b => join a (d+b)) _ P _ (y-d)
  · intro i
    refine ⟨bind₁ (Sum.elim (fun j => C (a j)) (fun j => C (d j) + X j)) (R i),fun u => ?_⟩
    rw [hr]
    change _ = eval₂Hom (RingHom.id Ω) u _
    rw [eval₂Hom_bind₁]
    congr 2
    funext j
    cases j <;> simp
  rintro b ⟨m,hm,hb⟩
  apply van
  refine ⟨m+n,by omega,?_⟩
  obtain ⟨v,hv⟩ := it (m+n) a d
  have eq : g^[m+n] b = 0 := by rw [add_comm,Function.iterate_add_apply,hb,Function.iterate_fixed gz]
  rw [hv,eq]
  have H := hv 0
  rw [add_zero,Function.iterate_fixed gz] at H
  rw [← H,Function.iterate_add_apply]
  change F^[n] (join a d) = 0 at fw
  rw [fw,Function.iterate_fixed Fz]
end II166
