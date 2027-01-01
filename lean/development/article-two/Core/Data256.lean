import Core.Log255
noncomputable section
namespace II256
open II106 Polynomial
variable {k : Type} [Field k] {l q u : ℕ} {I J : Type} {G : I → Type}
theorem goodExp (hu : 0 < u) {p : Polynomial ℚ} (h : good l p) :
    good l (expand ℚ u p) := by
  intro n
  rw [coeff_expand hu]
  split
  · exact h _
  · simp
theorem redExp (hu : 0 < u) (p : Polynomial ℚ) :
    red k (expand ℚ u p) = expand k u (red k p) := by
  ext n
  rw [II161.redCoeff,coeff_expand hu,coeff_expand hu,II161.redCoeff]
  split <;> simp
variable (t : Data l q I G) (i : J → I) (a : J → ℕ) (ha : ∀ j, 0 < a j)
def dilate (ha : ∀ j, 0 < a j) : Data l q J (fun j => G (i j)) where
  A j := expand ℚ (a j) (t.A (i j))
  B j := expand ℚ (a j) (t.B (i j))
  D j := expand ℚ (a j) (t.D (i j))
  more j := t.more (i j)
  P j d := expand ℚ (a j) (t.P (i j) d)
  p j g := expand ℚ (a j) (t.p (i j) g)
  a j g := a j * t.a (i j) g
  b j := t.b (i j)
  ok j := by
    obtain ⟨A,B,D,F,H⟩ := t.ok (i j)
    refine ⟨goodExp (ha j) A,goodExp (ha j) B,goodExp (ha j) D,?_,?_⟩
    · intro d hd
      obtain ⟨x,y,z⟩ := F d hd
      exact ⟨x,y,goodExp (ha j) z⟩
    · intro g
      obtain ⟨x,y,z,w⟩ := H g
      refine ⟨goodExp (ha j) x,?_,Nat.mul_pos (ha j) z,w⟩
      rw [expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X,zero_pow (ha j).ne',y]

open II174
theorem rfExp (hu : 0 < u) (p : Polynomial ℚ) :
    rf (red k (expand ℚ u p)) = sub k hu (rf (red k p)) := by
  rw [redExp hu]
  exact (sub_emb hu _).symm

theorem assemble [Fact l.Prime] [CharP (RatFunc k) l]
    (hq : 0 < q) (h : ∀ j, ∃ n : ℕ, a j ∣ q^n) (hc : ∀ j, Nat.Coprime (a j) l)
    (ht : tests k t)
    (one : ∀ j m, valid l q m → ¬ cob q (divA (dilate t i a ha) j m : kˣ → ℚ))
    (two : ∀ j m b n, valid l q m → valid l q n → (j,m) ≠ (b,n) →
      ∀ r : ℚ, 0 < r → ¬ cob q (fun y : kˣ =>
        divA (dilate t i a ha) j m y - r * divA (dilate t i a ha) b n y)) :
    tests k (dilate t i a ha) := by
  refine ⟨?_,one,two,?_⟩
  · intro j
    simp only [dilate,redExp (ha j),← map_mul]
    exact (expand_ne_zero (ha j)).mpr (ht.1 _)
  intro j
  obtain ⟨p,L,F⟩ := ht.2.2.2 (i j)
  have A : rf (red k (t.A (i j))) ≠ 0 :=
    (map_ne_zero_iff _ embInj).mpr (left_ne_zero_of_mul (left_ne_zero_of_mul (ht.1 _)))
  simp only [dilate,rfExp (ha j)]
  refine ⟨fun e => p (II254.reduce (ha j) hq (h j) l _ _ _ A e),?_,?_⟩
  · rintro n ⟨f,e⟩
    rw [redExp (ha j),← rfExp (ha j),redExp (ha j)] at e
    obtain ⟨m,g,eg⟩ := II255.reduceLog (ha j) hq (h j) (hc j) (red k (t.A (i j))) n f e
    exact L m ⟨g,eg⟩
  · rintro s r hr ⟨f,d,n,e⟩
    apply F s r hr
    apply II254.affine (ha j) hq (h j) l _ _ _ f d n
    rw [e,map_sum]
    apply Finset.sum_congr rfl
    intro g _
    unfold rf
    change _ = sub k (ha j) (embed k _ / embed k _)
    rw [map_div₀,sub_emb,sub_emb,redExp (ha j),pow_mul]
    simp only [map_mul (expand k (a j)),expand_C,map_pow (expand k (a j)),
      map_sub (expand k (a j)),map_one (expand k (a j)),expand_X]
    rfl
end II256
