import Core.Combination168
namespace II168
open II106 II150 II155
variable {C I : Type} [Field C] {G : I → Type} {q l : ℕ} [hp : Fact l.Prime]
    [CharP C l] [Algebra (ZMod l) C] {t : Data l q I G}

theorem family (w : Setup C q) (loc : Local21 t w.world) {J : Type} [Fintype J]
    (b : J → Σ i, G i) (m : J → ℕ) (unique : Function.Injective (fun j => (b j,m j)))
    (hm : ∀ j, valid l q (m j)) {v : ℕ} (η : Fin v → C) (ind : LinearIndependent (ZMod l) η)
    (x : J → Fin v → E C)
    (pos : ∀ j k, ∃ y : PowerSeries C, PowerSeries.coeff 0 y = 0 ∧ x j k = w.world.ps y)
    (eq : ∀ j k, x j k =
      w.world.inc (w.world.c (η k) * weightAt w.world (m j) (t.p (b j).1 (b j).2) /
        (1 - (w.world.x^(m j))^(t.a (b j).1 (b j).2))^(t.b (b j).1 (b j).2)) +
      w.world.inc (weightAt w.world (m j) (t.A (b j).1)) * w.a.τ (x j k) +
      w.world.inc (weightAt w.world (m j) (t.B (b j).1)) * (w.a.τ (x j k))^l)
    (γ : J → Fin v → ZMod l) (j0 : J) (k0 : Fin v) (nz : γ j0 k0 ≠ 0)
    (same : ∀ j k, γ j k ≠ 0 → (b j).1=(b j0).1 ∧ m j=m j0)
    (z : O C)
    (sum : ∑ j, ∑ k, w.world.inc (w.world.c (algebraMap (ZMod l) C (γ j k))) * x j k =
      w.world.inc z) : False := by
  classical
  let c := (b j0).1
  let H := {j : J // (b j).1 = c ∧ m j = m j0}
  let e (j : H) : G c := cast (congrArg G j.property.1) (b j.val).2
  have be (j : H) : b j.val = ⟨c,e j⟩ := by
    apply Sigma.ext
    · exact j.property.1
    exact (cast_heq (congrArg G j.property.1) (b j.val).2).symm
  have inj : Function.Injective e := by
    intro i j h
    apply Subtype.ext
    apply unique
    exact Prod.ext (by dsimp only; rw [be i,be j,h]) (i.property.2.trans j.property.2.symm)
  let X := Function.extend e (fun j => x j.val) 0
  let Γ := Function.extend e (fun j => γ j.val) 0
  have xe (j : H) : X (e j) = x j.val := inj.extend_apply _ _ _
  have ge (j : H) : Γ (e j) = γ j.val := inj.extend_apply _ _ _
  let S := Finset.univ.image e
  apply combination w loc c (m j0) (hm j0) (fun _ => η) (fun _ => ind) X S _ _ Γ _ z
  · rw [Finset.sum_image inj.injOn,← sum]
    simp only [xe,ge]
    apply Fintype.sum_of_injective (fun j : H => j.val) Subtype.val_injective
    · intro j hj
      apply Finset.sum_eq_zero
      intro k _
      have h : γ j k = 0 := by
        by_contra hn
        exact hj ⟨⟨j,same j k hn⟩,rfl⟩
      simp [h]
    intro j; rfl
  · intro g hg k
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    rw [xe]
    exact pos j.val k
  · intro g hg k
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
    rw [xe]
    have h := eq j.val k
    rw [be j,j.property.2] at h
    exact h
  · let i : H := ⟨j0,rfl,rfl⟩
    exact ⟨e i,Finset.mem_image_of_mem e (Finset.mem_univ i),k0,by rw [ge i]; exact nz⟩
end II168
