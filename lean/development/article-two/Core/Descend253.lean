import Core.Orbit252
noncomputable section
namespace II253
open II174 Polynomial
variable {k : Type} [Field k] {u q : ℕ}
theorem compose (hu : 0 < u) (hq : 0 < q) (f : RatFunc k) :
    sub k hu (sub k hq f) = sub k (Nat.mul_pos hu hq) f := by
  have E : embed k f.num / embed k f.denom = f := RatFunc.num_div_denom f
  rw [← E,map_div₀,map_div₀,map_div₀,sub_emb,sub_emb,sub_emb,sub_emb,
    sub_emb,sub_emb,expand_mul,expand_mul]

theorem commute (hu : 0 < u) (hq : 0 < q) (f : RatFunc k) :
    sub k hu (sub k hq f) = sub k hq (sub k hu f) := by
  rw [compose,compose]
  congr 2
  exact Nat.mul_comm _ _

theorem descend (hu : 0 < u) (hq : 0 < q) (h : ∃ n : ℕ, u ∣ q^n)
    (f : RatFunc k) (back : ∀ S : Subfield (RatFunc k),
      (sub k hu).fieldRange ≤ S → sub k hq f ∈ S → f ∈ S) :
    ∃ g, sub k hu g = f := by
  let R := (sub k hu).fieldRange
  obtain ⟨n,hn⟩ := h
  have H : sub k (pow_pos hq n) f ∈ R := by
    obtain ⟨v,hv⟩ := hn
    have pos := pow_pos hq n
    rw [hv] at pos
    have hp : 0 < v := Nat.pos_of_mul_pos_left pos
    refine ⟨sub k hp f, ?_⟩
    rw [compose]
    congr 2
    exact hv.symm

  clear hn
  induction n with
  | zero =>
    have E : embed k f.num / embed k f.denom = f := RatFunc.num_div_denom f
    rw [← E,map_div₀,sub_emb,sub_emb,pow_zero,expand_one,expand_one,E] at H
    exact H
  | succ n ih =>
    apply ih
    apply back (R.comap (sub k (pow_pos hq n)))
    · rintro _ ⟨g,rfl⟩
      exact ⟨_,commute hu (pow_pos hq n) g⟩
    change sub k (pow_pos hq n) (sub k hq f) ∈ R
    rw [compose]
    rw [show sub k (Nat.mul_pos (pow_pos hq n) hq) = sub k (pow_pos hq (n+1)) by congr 1 <;> exact (pow_succ q n).symm]
    exact H
end II253
