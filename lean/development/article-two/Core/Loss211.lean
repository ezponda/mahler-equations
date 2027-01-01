import Core.Bounds116
noncomputable section
namespace II211
open Finset
open scoped Classical
variable {t D u A : ℕ}
def mass (x : Fin t → ℕ) := ∑ i, x i
def simplex (t D : ℕ) : Finset (Fin t → ℕ) :=
  ((univ : Finset (Fin t → Fin D)).image (fun x i => (x i).val)).filter (fun x => mass x < D)
theorem small (x : Fin t → ℕ) (i : Fin t) : x i ≤ mass x :=
  single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ i)
theorem mem {x : Fin t → ℕ} : x ∈ simplex t D ↔ mass x < D := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_image.mpr ⟨fun i => ⟨x i,(small x i).trans_lt h⟩,mem_univ _,rfl⟩
theorem update (x : Fin t → ℕ) (i : Fin t) (j : ℕ) :
    mass (Function.update x i j) + x i = mass x + j := by
  unfold mass
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ x (mem_univ i)]
  have h : ∑ k ∈ univ.erase i, Function.update x i j k = ∑ k ∈ univ.erase i, x k :=
    sum_congr rfl fun k hk => Function.update_of_ne (mem_erase.mp hk).1 _ _
  rw [h,Function.update_self]
  omega

theorem boundary (t D u : ℕ) :
    ((simplex t D).card-(simplex t (D-u)).card)*(D-u) ≤ (simplex t D).card*t*u := by
  let S := simplex t D \ simplex t (D-u)
  let pairs (x : Fin t → ℕ) := univ.sigma fun i => range (x i)
  let X := S.sigma pairs
  have inside (x) (h : x ∈ S) : D-u ≤ mass x ∧ mass x < D := by
    simpa [S,mem,and_comm] using h
  have lo : S.card*(D-u) ≤ X.card := by
    rw [show X = S.sigma pairs from rfl,card_sigma,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x h
    simpa [pairs,card_sigma,mass] using (inside x h).1
  let f : (Σ _ : Fin t → ℕ, Σ _ : Fin t, ℕ) → (Fin t → ℕ) × Fin t × ℕ :=
    fun z => (Function.update z.1 z.2.1 z.2.2,z.2.1,mass z.1-(D-u))
  have hi : X.card ≤ ((simplex t D) ×ˢ (univ : Finset (Fin t)) ×ˢ range u).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨x,i,j⟩ h
      obtain ⟨hx,hij⟩ := mem_sigma.mp h
      obtain ⟨a,b⟩ := inside x hx
      have hj : j < x i := mem_range.mp (mem_sigma.mp hij).2
      have := update x i j
      simp only [f,mem_coe,mem_product,mem,mem_univ,mem_range,true_and]
      omega
    · rintro ⟨x,i,j⟩ hx ⟨y,k,m⟩ hy e
      simp only [f,Prod.mk.injEq] at e
      obtain ⟨h,rfl,g⟩ := e
      have jm : j = m := by simpa using congrFun h i
      subst m
      have ax := (inside x (mem_sigma.mp hx).1).1
      have ay := (inside y (mem_sigma.mp hy).1).1
      have hxy : x = y := by
        funext z
        by_cases zz : z = i
        · subst z
          have a := update x i j
          have b := update y i j
          rw [h] at a
          omega
        · simpa [Function.update_of_ne zz] using congrFun h z
      rw [hxy]
  have sub : simplex t (D-u) ⊆ simplex t D := fun x hx => mem.mpr ((mem.mp hx).trans_le (Nat.sub_le _ _))
  simpa [S,card_sdiff_of_subset sub,mul_assoc] using lo.trans hi

theorem loss (t u A : ℕ) (hu : 1 ≤ u) (ha : 1 ≤ A) :
    let D := A*(t+1)*u+1
    A*((simplex t D).card-(simplex t (D-u)).card) ≤ (simplex t D).card := by
  intro D
  by_cases ht : t = 0
  · have le := boundary t D u
    have du : u < D := by unfold D; rw [ht]; simp; nlinarith
    rw [ht] at *
    simp at le
    rcases le with h|h
    · simp [h]
    · omega
  apply le_of_mul_le_mul_right _ (show 0 < t*u by positivity)
  have du : A*(t*u) ≤ D-u := by
    apply Nat.le_sub_of_add_le
    unfold D
    nlinarith
  calc
    _ = ((simplex t D).card-(simplex t (D-u)).card)*(A*(t*u)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ du).trans (by simpa [mul_assoc] using boundary t D u)
end II211
