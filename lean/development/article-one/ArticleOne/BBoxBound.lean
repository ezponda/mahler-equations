import ArticleOne.BMultipleCost
noncomputable section
namespace I6B
open ArticleI MvPolynomial Elim
open scoped Classical
variable {k d H B : ℕ} {α : K} (L : Lattice α)

theorem pol_entry (c : Fin (H+1) × Mon k d → K) (s : Fin k →₀ ℕ) (n : ℕ) :
    ((pol c).coeff s).coeff n = 0 ∨ ∃ p, ((pol c).coeff s).coeff n = c p := by
  by_cases h : ∃ p : Fin (H+1) × Mon k d, expVec p.2 = s ∧ p.1.val = n
  · obtain ⟨p,rfl,rfl⟩ := h
    exact Or.inr ⟨p,read_pol c p⟩
  left
  rw [pol,coeff_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro p _
  rw [coeff_monomial]
  split
  · rename_i e
    rw [Polynomial.coeff_C_mul_X_pow,ite_eq_right (fun z => h ⟨p,e,z.symm⟩)]
  simp

theorem encode_bound (x : Box k d H B) : Controlled L H (B*L.cost) (encode x) := by
  refine ⟨(pol_degree _).2,?_⟩
  intro s n
  unfold encode
  rcases pol_entry (fun p => ((x p).val : K)) s n with z | ⟨p,z⟩
  · rw [z]; exact L.zero
  rw [z]
  have h : smallInt B ((x p).val : K) := ⟨(x p).val,by simp,by simp⟩
  simpa using L.scale L.unit_bound h

theorem co_bound (x : CoBox k d H L.e B) : Controlled L H B (encodeCo L.w x) := by
  refine ⟨(pol_degree _).2,?_⟩
  intro s n
  unfold encodeCo
  rcases pol_entry (fun p => coord L.w (x p)) s n with z | ⟨p,z⟩
  · rw [z]; exact L.zero
  rw [z]
  exact ⟨fun i => (x p i).val,fun i => by simp,by simp [coord]⟩

theorem encode_integer (x y : Box k d H B) (s : Fin k →₀ ℕ) (n : ℕ) :
    smallInt B (((encode x - encode y).coeff s).coeff n) := by
  have E (w : Box k d H B) :
      ∃ z : ℕ, z ≤ B ∧ (z : K) = ((encode w).coeff s).coeff n := by
    unfold encode
    rcases pol_entry (fun p => ((w p).val : K)) s n with z | ⟨p,z⟩
    · exact ⟨0,Nat.zero_le _,by simp [z]⟩
    exact ⟨_,(w p).isLt.le,z.symm⟩
  obtain ⟨a,ha,ea⟩ := E x
  obtain ⟨b,hb,eb⟩ := E y
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,Polynomial.coeff_sub,← ea,← eb]
  exact ⟨(a : ℤ)-b,by simp,by omega⟩
end I6B
