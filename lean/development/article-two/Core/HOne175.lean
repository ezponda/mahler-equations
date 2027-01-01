import Core.Defs175
namespace II175
open II106 II174 Finset
variable {C I : Type} [Field C] {G : I → Type} {q l : ℕ}

theorem telescope {x : Cˣ} {n : ℕ} (h : Period q x n) {f : Cˣ → ℚ} (e : cob q f) :
    ∑ j ∈ range n, f (x^(q^j)) = 0 := by
  obtain ⟨u,hu⟩ := e
  have H := sum_range_sub (fun j => u (x^(q^j))) n
  simp only [pow_zero,pow_one,h.2,sub_self] at H
  simp only [hu,← pow_mul,← pow_succ]
  exact H

theorem h1 (t : Data l q I G) (h : H1 l q (fun i => red C (t.A i))) :
    (∀ i m, valid l q m → ¬ cob q (divA t i m : Cˣ → ℚ)) ∧
    (∀ i m j n, valid l q m → valid l q n → (i,m) ≠ (j,n) →
      ∀ r : ℚ, 0 < r → ¬ cob q (fun y : Cˣ => divA t i m y - r * divA t j n y)) := by
  constructor
  · intro i m hm e
    obtain ⟨x,n,hx,ne⟩ := h.1 i m hm
    exact ne (telescope hx e)
  · intro i m j n hm hn neq r _ e
    obtain ⟨x,k,hx,ne⟩ := h.2 i m j n hm hn neq r
    have H := telescope hx e
    rw [sum_sub_distrib,← Finset.mul_sum,sub_eq_zero] at H
    exact ne H
end II175
