import ArticleOne.I4ContactoAnglePairs
open Real Finset
open scoped Classical ENNReal
namespace I4Contacto.Angles

theorem construction {p q H n : ℕ} {P L ε a Y W D t : ℝ}
    (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    (pl : 0 < L) (cost : 2*ε*L ≤ exp (-(2*P)))
    (margin : log p+2*log q ≤ P) (gap : 2*(exp P)^2*((H:ℝ)^2)^2 < L)
    (pa : 0 ≤ a) (py : 0 ≤ Y) (pw : 0 ≤ W) (pd : 0 ≤ D)
    (pt : log p ≤ t) (qt : log q ≤ t)
    (px : H < exp a) (height : 2*(H:ℝ)^2 < exp (Y-a-W))
    (fit : a+W ≤ Y) (scale : 1 ≤ exp Y*ε)
    (large : ∀ A : Atlas p q H P L,
      (∀ i ∈ A.s, ∀ j ∈ A.s, i ≠ j →
        Separate (clipped (A.w i) P L (a+W) (Y+D)) (clipped (A.w j) P L (a+W) (Y+D))) →
      (∀ i ∈ A.s, ∀ x y, region (A.w i) P L x y → 0 < x) →
      ENNReal.ofReal ((D+a+W+2*log q)*20*n*t + (D+4*W)*t) <
        area (remainder A a Y W D t)) :
    ∃ m : ℕ, Y ≤ m*log q ∧ m*log q ≤ Y+D+a+W+log q ∧
      ∃ S : Finset ℕ, n < S.card ∧
      (∀ i ∈ S, i*log p ∈ Set.Icc a (a+W) ∧ good p q H ε i (second p q m i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → i*log p+19*t ≤ j*log p := by
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have pp : 0 < log p := log_pos (by exact_mod_cast hp)
  have pos := pp.trans_le pt
  obtain ⟨T,bd,mem⟩ := pairs (D:=D) hp hq pa pw px height fit scale
  suffices h : ∀ A : Atlas p q H P L,
      ENNReal.ofReal (((levels Y W D a (log q)).card:ℝ)*20*n*(log q*t)) <
        area (interior A a Y W D t) by
    obtain ⟨m,hm,s⟩ := select cop hp hq pl cost T bd margin gap pa py pt qt mem h
    obtain ⟨l,u⟩ := levelRange py pa pw pd pq hm
    exact ⟨m,l,u,s⟩
  intro A
  have h := large A (packing A cop (by omega) (by omega) gap _ _)
    (fun i hi x y => rightOfZero A hq gap (by linarith) i hi)
  by_contra! e
  apply h.not_ge
  refine (boundary A a Y W D t pw pd pos.le).trans ((add_le_add e le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add_left
  have l := levelCard py pa pw pd pq
  nlinarith only [mul_le_mul_of_nonneg_right l (show 0 ≤ 20*(n:ℝ)*t by positivity)]
