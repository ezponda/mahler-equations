import ArticleOne.BPrepare
noncomputable section
namespace I6B.Elim
open ArticleI
open scoped Classical
variable {A : Type} [CommRing A] [Algebra K A]
variable {a m k r : ℕ}

theorem free_low (V : Vars A a m k) (i : Fin m) : V.w i ∈ box V 0 0 1 0 := by
  apply Submodule.subset_span
  refine ⟨⟨0,0,Pi.single i 1,0⟩,by simp [Fits,wt,Pi.single_apply],?_⟩
  simp only [Vars.term,pow_zero,Pi.zero_apply,Finset.prod_const_one,one_mul,mul_one]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ ne; simp [ne]
  simp

def splitIndex (k : ℕ) (j : Fin r) : (Fin k × {i : Fin r // i ≠ j}) ≃ Fin (R r k) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_subtype_compl (fun i => i = j),
      Fintype.card_subtype_eq,Fintype.card_fin,Fintype.card_fin]; rfl)

theorem coords (z : A) (y : Fin a → A) (x : Fin k → Fin r → A)
    (v : Fin r → K) (j : Fin r) (p : v j ≠ 0) :
    ∃ V : Vars A a (R r k) k, V.z = z ∧ V.y = y ∧
      (∀ i t, x i t ∈ box V 0 0 1 1) ∧
      (∀ i t, x i t - v t • V.u i ∈ box V 0 0 1 0) := by
  let u := fun i => (v j)⁻¹ • x i j
  let w := fun q : Fin k × {i : Fin r // i ≠ j} => x q.1 q.2 - v q.2 • u q.1
  let V : Vars A a (R r k) k := ⟨z,y,w ∘ (splitIndex k j).symm,u⟩
  have E (i : Fin k) (t : Fin r) : x i t - v t • V.u i ∈ box V 0 0 1 0 := by
    by_cases h : t = j
    · subst t
      change x i j - v j • (v j)⁻¹ • x i j ∈ _
      rw [smul_inv_smul₀ p,sub_self]
      exact Submodule.zero_mem _
    have H := free_low V (splitIndex k j (i,⟨t,h⟩))
    change w ((splitIndex k j).symm _) ∈ _ at H
    rw [Equiv.symm_apply_apply] at H
    exact H
  refine ⟨V,rfl,rfl,?_,E⟩
  intro i t
  have H := box_mono (E i t) le_rfl (show 0 ≤ 1 by decide)
  simpa only [sub_add_cancel] using Submodule.add_mem _ H
    ((box V 0 0 1 1).smul_mem (v t) (private_mem V i))

def diff (base : Fin k) (x : Fin k → Fin r → A) (t : Fin (L r k)) :=
  let q := (splitIndex r base).symm t
  x q.2 q.1 - x base q.1
end I6B.Elim
