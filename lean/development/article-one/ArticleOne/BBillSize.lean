import ArticleOne.BBill
noncomputable section
namespace I6B
open ArticleI Real
open scoped Classical
variable {k d H N J L : ℕ → ℕ} {S : Alphabet} {r : ℕ} {α : K}

def narrow (r : ℕ) (k : ℕ → ℕ) := ∃ c : ℕ, ∀ n, k n ≤ c*(n+2)^r

theorem narrow.modest (p : narrow r k) : Modest k := by
  obtain ⟨c,h⟩ := p
  exact ((Modest.const c).mul (Modest.arg.pow r)).mono h

theorem narrow.y (p : narrow r k) (Λ : Lattice α) (F u : ℕ) :
    narrow r fun n => ySize Λ F u (k n) := by
  obtain ⟨c,h⟩ := p
  refine ⟨ySize Λ F u c,fun n => ?_⟩
  let a := 2*F*Λ.e*(bits Λ.cost+1)*u
  change 1+u+a*k n ≤ (1+u+a*c)*(n+2)^r
  rw [add_mul _ (a*c),mul_assoc a c]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.mul_le_mul_left _ (h n))

theorem narrow.band (S : Alphabet) (g : S) (hs : Bases S) (c i : ℕ)
    (n' : Exponential N) (bound : ∀ n, k n ≤ i*(band S (N n) c).card) :
    narrow (S.card-1) k := by
  obtain ⟨a,h⟩ := ((Exponential.const c).mul n').linear
  refine ⟨i*((Nat.log 2 c+1)*a^(S.card-1)),fun n => ?_⟩
  rw [mul_assoc,mul_assoc _ (a^_),← mul_pow]
  exact (bound n).trans (Nat.mul_le_mul_left _ ((band_upper hs g _ _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h n) _))))

theorem bill_size (S : Alphabet) (b D Z C : ℕ) {F : ℕ} (pf : 0 < F)
    (hr : 1 ≤ r) (p : narrow r k) (q : narrow r d)
    (h : Exponential H) (l : Exponential L) (n' : Exponential N) (J : ℕ → ℕ) :
    ∃ c : ℕ, ∀ n, bill S (k n) (d n) (H n) (J n/F+1) (N n) Z b D (L n) C ≤
      (J n : ℝ)/F * Real.log 2 +
      (10*((c : ℝ)+1)^2) * ((n+2 : ℕ) : ℝ)^r * (1+Real.log (n+2 : ℕ)) := by
  have t := cutoff_size S b D Z h p.modest q.modest l n'
  obtain ⟨ak,bk⟩ := p
  obtain ⟨ad,bd⟩ := q
  obtain ⟨ah,bh⟩ := h.add (Exponential.const 1)
  have pd : narrow r d := ⟨ad,bd⟩
  have pk : narrow r k := ⟨ak,bk⟩
  obtain ⟨a1,b1⟩ := pd.modest.add (Modest.const 1)
  obtain ⟨a2,b2⟩ := (Modest.const 1).add
    (pk.modest.mul ((Modest.const C).mul (t.pow (S.card+D))))
  let c := ak+ad+ah+a1+a2
  refine ⟨c,fun n => ?_⟩
  apply budget_upper (by omega) _ _ _ _ hr (Nat.cast_nonneg _) _ pf
  · exact (bk n).trans (Nat.mul_le_mul_right _ (by unfold c; omega))
  · exact (bd n).trans (Nat.mul_le_mul_right _ (by unfold c; omega))
  · exact (bh n).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by unfold c; omega)))
  · exact (b1 n).trans (Nat.pow_le_pow_right (by omega) (by unfold c; omega))
  exact_mod_cast (b2 n).trans (Nat.pow_le_pow_right (by omega) (show a2 ≤ c by unfold c; omega))
end I6B
