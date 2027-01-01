import ArticleOne.I4ContactoAngleAtlas
open Real Finset
open scoped Classical
namespace I4Contacto.Angles
variable {p q H : ℕ} {ε P L : ℝ}

def Free (a : Atlas p q H P L) (U V t x y : ℝ) :=
  ∀ i ∈ a.s, t ≤ (clipped (a.w i) P L U V).leg → ¬ region (a.w i) P L x y

theorem occupied (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    (pl : 0 < L) (cost : 2*ε*L ≤ exp (-(2*P))) (T : Finset (ℕ × ℕ))
    (bounds : ∀ u ∈ T, H < p^u.1 ∧ 2*H^2 < q^u.2 ∧ 1 ≤ (p:ℝ)^u.1*q^u.2*ε)
    (margin : log p+2*log q ≤ P) (gap : 2*(exp P)^2*((H:ℝ)^2)^2 < L) :
    ∃ a : Atlas p q H P L, ∀ (m : ℕ) (l r x y U V : ℝ),
      0 ≤ l → l+log p ≤ r → r ≤ m*log q → |x+y-m*log q| ≤ log q →
      r ≤ U → x+y-l ≤ V → x ∈ Set.Icc l r →
      (∀ i : ℕ, i*log p ∈ Set.Icc l r → (i,second p q m i) ∈ T) →
      Free a U V (r-l) x y →
      ∃ i : ℕ, i*log p ∈ Set.Icc l r ∧ good p q H ε i (second p q m i) := by
  obtain ⟨a,cover⟩ := build cop hp hq pl cost T bounds
  refine ⟨a,?_⟩
  intro m l r x y U V lo wide fit near u v hx mem free
  by_contra! h
  have all (z) (hz : z ∈ Set.Icc l r) : ∃ i ∈ a.s, region (a.w i) P L z (x+y-z) := by
    obtain ⟨i,hi,c,d⟩ := rounded hp hq lo wide fit near margin z hz
    obtain ⟨k,hk,b⟩ := cover _ (mem i hi) (h i hi)
    exact ⟨k,hk,b _ _ c d⟩
  obtain ⟨i,hi,len,total⟩ := segment a.s a.w a.eq cop (by omega) (by omega)
    a.size gap (hx.1.trans hx.2) u v a.nz all
  exact free i hi len (by simpa using total x hx)

lemma insideRegion (w : Witness p q) {U V x y : ℝ}
    (h : Inside (clipped w P L U V) (x+y) (x-y)) : region w P L x y := by
  unfold Inside clipped at h
  dsimp only at h
  rw [abs_lt] at h
  have a := min_le_right U (w.i*log p+P)
  have b := min_le_right V (w.j*log q+P)
  refine ⟨by linarith,by linarith,?_⟩
  by_cases pos : 0 < |ratio w| * L
  · exact (log_le_iff_le_exp pos).mp h.1.le
  exact (le_of_not_gt pos).trans (exp_pos _).le

theorem packing (a : Atlas p q H P L) (cop : p.Coprime q) (hp : 0 < p) (hq : 0 < q)
    (gap : 2*(exp P)^2*((H:ℝ)^2)^2 < L) (U V : ℝ) :
    ∀ i ∈ a.s, ∀ j ∈ a.s, i ≠ j →
      Separate (clipped (a.w i) P L U V) (clipped (a.w j) P L U V) := by
  intro i hi j hj ne w v x y
  let X := (w+v)/2
  let Y := (w-v)/2
  rw [show w=X+Y by unfold X Y;ring,show v=X-Y by unfold X Y;ring] at x y
  exact ne ((a.eq i hi).symm.trans ((separate cop hp hq _ _ (a.size i hi) (a.size j hj)
    gap (insideRegion _ x) (insideRegion _ y)).trans (a.eq j hj)))
