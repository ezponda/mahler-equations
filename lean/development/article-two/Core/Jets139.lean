import Core.Affine138
namespace II139
variable {K : Type} [Field K]
theorem jets (p : ℕ) [Fact p.Prime] [CharP K p] (σ : K ≃+* K)
    (a b d l m r s t w : K) (ha : a ≠ 0) (hr : r ≠ 0)
    (P0 : r*a = l*σ r)
    (P1 : r*b+s*a^p = l*σ s + m*(σ r)^p)
    (Q0 : t*a+r*d = l*σ t)
    (Q1 : t*b+w*a^p+s*d^p = l*σ w + m*(σ t)^p) :
    ∃ u v : K, σ u-u = d/a ∧ σ v - a^(p-1)*v = (b/a)*(u-(σ u)^p) := by
  let u := t/r
  let v := (w-s*u^p)/r
  have T : t = r*u := by unfold u; field_simp
  have W : w = r*v+s*u^p := by unfold v; field_simp; ring
  rw [T,map_mul] at Q0
  have U : a*σ u = a*u + d := by
    apply mul_left_cancel₀ hr
    linear_combination σ u * P0 - Q0
  rw [T,W,map_add,map_mul,map_mul,map_pow,map_mul,mul_pow] at Q1
  have E := congrArg (fun x : K => x^p) U
  rw [add_pow_char,mul_pow,mul_pow] at E
  refine ⟨u,v,?_,?_⟩
  · field_simp
    linear_combination U
  apply mul_left_cancel₀ ha
  have V : a*a^(p-1) = a^p := by rw [← pow_succ',Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [mul_sub,← mul_assoc,V,← mul_assoc,mul_div_cancel₀ _ ha]
  apply mul_left_cancel₀ hr
  linear_combination σ v * P0 + (σ u)^p * P1 - Q1 - s * E
theorem shifted [IsAlgClosed K] (p : ℕ) [hp : Fact p.Prime] [CharP K p] (σ : K ≃+* K)
    (a b d l m r s t w : K) (ha : a ≠ 0) (hr : r ≠ 0) (n : ℕ)
    (P0 : r*a^(p^n) = l*σ r)
    (P1 : r*b^(p^n)+s*a^(p^(n+1)) = l*σ s + m*(σ r)^p)
    (Q0 : t*a^(p^n)+r*d^(p^n) = l*σ t)
    (Q1 : t*b^(p^n)+w*a^(p^(n+1))+s*d^(p^(n+1)) = l*σ w + m*(σ t)^p) :
    ∃ u v : K, σ u-u = d/a ∧ σ v - a^(p-1)*v = (b/a)*(u-(σ u)^p) := by
  rw [pow_succ p n,pow_mul] at P1
  rw [pow_succ p n,pow_mul,pow_mul] at Q1
  obtain ⟨U,V,e,f⟩ := jets p σ _ _ _ l m r s t w (pow_ne_zero _ ha) hr P0 P1 Q0 Q1
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq U (pow_pos hp.out.pos n)
  obtain ⟨v,rfl⟩ := IsAlgClosed.exists_pow_nat_eq V (pow_pos hp.out.pos n)
  refine ⟨u,v,?_,?_⟩
  · apply (iterateFrobeniusEquiv K p n).injective
    rw [map_sub,map_div₀]
    rw [map_pow] at e
    exact e
  · apply (iterateFrobeniusEquiv K p n).injective
    rw [map_sub,map_mul,map_mul,map_div₀,map_sub,map_pow,map_pow]
    simp only [map_pow] at f
    exact f
