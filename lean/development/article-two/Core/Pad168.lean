import Core.Relation168
namespace II168
open MvPolynomial
variable {I J Ω E : Type} [Field Ω] [Field E] {l : ℕ}

theorem densityDown (f : (J → Ω) → J → Ω) (g : (I → Ω) → I → Ω)
    (e : I → J) (inj : Function.Injective e) (eq : ∀ y, f y ∘ e = g (y ∘ e))
    (h : II166.KDense f) : II166.KDense g := by
  intro P van
  apply rename_injective e inj
  rw [map_zero]
  apply h
  rintro x ⟨n,hn,hx⟩
  rw [eval_rename]
  apply van
  refine ⟨n,hn,?_⟩
  have it (k : ℕ) : f^[k] x ∘ e = g^[k] (x ∘ e) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (f:=g),eq,ih]
  rw [← it,hx]
  rfl

theorem pad [Fintype I] [Fintype J] (ι : Ω →+* E) (σ : Ω ≃+* Ω) (x : J → E)
    (f : (J → Ω) → J → Ω) (g : (I → Ω) → I → Ω) (e : I → J)
    (inj : Function.Injective e) (eq : ∀ y, f y ∘ e = g (y ∘ e))
    (h : Relation l ι σ (x ∘ e) g) : Relation l ι σ x f := by
  classical
  obtain ⟨P,add,⟨i,hi⟩,⟨c,hc⟩,a,b,ha,law⟩ := h
  let Q : J → Polynomial Ω := Function.extend e P 0
  have hit (k : I) : Q (e k) = P k := inj.extend_apply P 0 k
  have miss (j : J) (hj : j ∉ Set.range e) : Q j = 0 := by
    simp [Q,show ¬ ∃ i, e i = j from hj]
  have sum {A : Type} [AddCommMonoid A] (H : J → Polynomial Ω → A)
      (zero : ∀ j, H j 0 = 0) : ∑ j, H j (Q j) = ∑ k, H (e k) (P k) := by
    symm
    apply Fintype.sum_of_injective e inj
    · intro j hj; rw [miss j hj,zero]
    intro k; rw [hit]
  refine ⟨Q,?_,⟨e i,by rw [hit]; exact hi⟩,⟨c,?_⟩,a,b,ha,?_⟩
  · intro j u v
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj
      rw [hit]; exact add k u v
    simp [miss j hj]
  · rw [sum (A:=E) (fun j p => p.eval₂ ι (x j)) (by simp)]
    exact hc
  intro y
  rw [sum (A:=Ω) (fun j p => p.eval (f y j)) (by simp),
      sum (A:=Ω) (fun j p => (p.map σ.toRingHom).eval (y j)) (by simp)]
  simpa only [← eq y,Function.comp_apply] using law (y ∘ e)
end II168
