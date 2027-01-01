import Core.Data256
noncomputable section
namespace II257
open II106 II174 II176 II256
variable {k : Type} [Field k] {l q u : ℕ} {I J : Type} {G : I → Type}
theorem cancel (hq : 0 < q) (h : ∃ n : ℕ, u ∣ q^n)
    (d : kˣ →₀ ℚ) (e : cob q (fun y => d (y^u))) : cob q (⇑d) := by
  obtain ⟨n,v,hv⟩ := h
  have pos := pow_pos hq n
  rw [hv] at pos
  have vp := Nat.pos_of_mul_pos_left pos
  obtain ⟨f,hf⟩ := e
  have E : cob q (fun y => d (y^(q^n))) := by
    refine ⟨pull v f,fun y => ?_⟩
    dsimp only at hf ⊢
    rw [hv,Nat.mul_comm u v,pow_mul,hf,pull_apply vp,pull_apply vp,
      ← pow_mul,← pow_mul,Nat.mul_comm v q]
  clear pos vp hv
  induction n with
  | zero => simpa using E
  | succ n ih =>
    obtain ⟨g,hg⟩ := E
    apply ih
    refine ⟨g - pull (q^n) d,fun y => ?_⟩
    dsimp only at hg ⊢
    rw [Finsupp.sub_apply,Finsupp.sub_apply,pull_apply (pow_pos hq n),
      pull_apply (pow_pos hq n),← pow_mul,← pow_succ',hg]
    ring

variable (t : Data l q I G) (i : J → I) (a : J → ℕ) (ha : ∀ j, 0 < a j)
theorem site (ht : tests k t) (j : J) (hn : (a j : k) ≠ 0) (m : ℕ) (y : kˣ) :
    divA (dilate t i a ha) j m y = divA t (i j) m (y^(a j)) := by
  have pn := left_ne_zero_of_mul (left_ne_zero_of_mul (ht.1 (i j)))
  simp only [divA,dilate,redExp (ha j),root_expand _ pn _ (pow_ne_zero m y.ne_zero) _ hn,
    Units.val_pow_eq_pow_val,← pow_mul,Nat.mul_comm m (a j)]

theorem one (ht : tests k t) (hq : 0 < q) (j : J) (hn : (a j : k) ≠ 0)
    (h : ∃ n : ℕ, a j ∣ q^n) (m : ℕ) (hm : valid l q m) :
    ¬ cob q (divA (dilate t i a ha) j m : kˣ → ℚ) := by
  intro e
  have D : (divA t (i j) m : kˣ → ℚ) = ⇑(pull m (rootsQ (red k (t.A (i j))))) := by
    funext y
    rw [pull_apply hm.1]
    rfl
  apply ht.2.1 (i j) m hm
  rw [D]
  apply cancel hq h
  rw [← D]
  exact (show (fun y : kˣ => divA t (i j) m (y^a j)) = divA (dilate t i a ha) j m
    from funext fun y => (site t i a ha ht j hn m y).symm).symm ▸ e

theorem two (ht : tests k t) (hq : 0 < q) (j b : J) (hn : (a j : k) ≠ 0)
    (h : ∃ n : ℕ, a j ∣ q^n) (m n : ℕ) (hm : valid l q m) (hv : valid l q n)
    (eq : a j = a b) (ne : (i j,m) ≠ (i b,n)) (r : ℚ) (hr : 0 < r) :
    ¬ cob q (fun y : kˣ => divA (dilate t i a ha) j m y - r * divA (dilate t i a ha) b n y) := by
  intro e
  have D : (fun y : kˣ => divA t (i j) m y - r * divA t (i b) n y) =
      ⇑(pull m (rootsQ (red k (t.A (i j)))) - r • pull n (rootsQ (red k (t.A (i b))))) := by
    funext y
    simp only [Finsupp.sub_apply,Finsupp.smul_apply,pull_apply hm.1,pull_apply hv.1,
      smul_eq_mul]
    rfl
  apply ht.2.2.1 (i j) m (i b) n hm hv ne r hr
  rw [D]
  apply cancel hq h
  rw [← D]
  have hb : (a b : k) ≠ 0 := eq ▸ hn
  simp only [site t i a ha ht j hn,site t i a ha ht b hb,← eq] at e
  exact e
end II257
