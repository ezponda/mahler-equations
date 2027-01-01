import ArticleOne.I4ContactoAngles
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
variable {p q : ℕ}

noncomputable def ratio (w : Witness p q) := (w.a:ℝ)/w.b

lemma ratioEq (u v : Witness p q) : ratio u = ratio v ↔ u.a*v.b = v.a*u.b := by
  have a := u.pos
  have b := v.pos
  unfold ratio
  rw [div_eq_div_iff (by positivity) (by positivity)]
  norm_cast

def merge (u v : Witness p q) (e : ratio u = ratio v) : Witness p q where
  a := u.a*v.b
  b := u.b*v.b
  pos := Nat.mul_pos u.pos v.pos
  i := u.i
  j := v.j
  dp := dvd_mul_of_dvd_left u.dp _
  dq := by
    rw [(ratioEq u v).mp e,Nat.cast_mul,mul_comm (u.b:ℤ),← sub_mul]
    exact dvd_mul_of_dvd_left v.dq _

lemma ratioMerge (u v : Witness p q) (e : ratio u = ratio v) :
    ratio (merge u v e) = ratio u := by
  rw [ratioEq]
  dsimp [merge]
  push_cast
  ring

theorem envelope {α : Type} (s : Finset α) (w : α → Witness p q)
    {H : ℕ} (size : ∀ i ∈ s, (w i).b ≤ H) (r : ℝ) (hr : r ∈ s.image (ratio ∘ w)) :
    ∃ z : Witness p q, ratio z = r ∧ z.b ≤ H^2 ∧
      (∀ i ∈ s, ratio (w i) = r → (w i).i ≤ z.i ∧ (w i).j ≤ z.j) ∧
      ∃ i ∈ s, ratio (w i) = r ∧ (w i).j = z.j := by
  let T := s.filter fun i => ratio (w i) = r
  have non : T.Nonempty := by
    obtain ⟨i,hi,e⟩ := mem_image.mp hr
    exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  obtain ⟨i,hi,a⟩ := exists_max_image T (fun x => (w x).i) non
  obtain ⟨j,hj,b⟩ := exists_max_image T (fun x => (w x).j) non
  obtain ⟨si,ei⟩ := mem_filter.mp hi
  obtain ⟨sj,ej⟩ := mem_filter.mp hj
  let e := ei.trans ej.symm
  refine ⟨merge (w i) (w j) e,(ratioMerge _ _ e).trans ei,?_,?_,j,sj,ej,rfl⟩
  · rw [sq]; exact Nat.mul_le_mul (size i si) (size j sj)
  intro k hk ek
  have h : k ∈ T := mem_filter.mpr ⟨hk,ek⟩
  exact ⟨a k h,b k h⟩
