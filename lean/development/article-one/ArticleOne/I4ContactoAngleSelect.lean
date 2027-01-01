import ArticleOne.I4ContactoAngleGrid
open Real Finset
open scoped Classical ENNReal
namespace I4Contacto.Angles
noncomputable section

def interior {p q H : ℕ} {P L : ℝ} (A : Atlas p q H P L) (a Y W D t : ℝ) :=
  {z : ℝ × ℝ | z.1 ∈ Set.Icc a (a+W-t) ∧ z.2 ∈ Set.Icc (Y+2*t) (Y+D-2*t) ∧
    Free A (a+W) (Y+D) t z.1 z.2}

theorem select {p q H n : ℕ} {P L ε a Y W D t : ℝ}
    (cop : p.Coprime q) (hp : 1 < p) (hq : 1 < q)
    (pl : 0 < L) (cost : 2*ε*L ≤ exp (-(2*P))) (T : Finset (ℕ × ℕ))
    (bounds : ∀ u ∈ T, H < p^u.1 ∧ 2*H^2 < q^u.2 ∧ 1 ≤ (p:ℝ)^u.1*q^u.2*ε)
    (margin : log p+2*log q ≤ P) (gap : 2*(exp P)^2*((H:ℝ)^2)^2 < L)
    (pa : 0 ≤ a) (py : 0 ≤ Y) (pt : log p ≤ t) (qt : log q ≤ t)
    (includePairs : ∀ m ∈ levels Y W D a (log q), ∀ i : ℕ,
      i*log p ∈ Set.Icc a (a+W) → (i,second p q m i) ∈ T)
    (large : ∀ A : Atlas p q H P L,
      ENNReal.ofReal (((levels Y W D a (log q)).card:ℝ)*20*n*(log q*t)) <
        area (interior A a Y W D t)) :
    ∃ m ∈ levels Y W D a (log q), ∃ S : Finset ℕ, n < S.card ∧
      (∀ i ∈ S, i*log p ∈ Set.Icc a (a+W) ∧ good p q H ε i (second p q m i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i < j → i*log p+19*t ≤ j*log p := by
  obtain ⟨A,ok⟩ := occupied cop hp hq pl cost T bounds margin gap
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have pp : 0 < log p := log_pos (by exact_mod_cast hp)
  have pos := pp.trans_le pt
  obtain ⟨m,hm,S,sub,num,cells,sp⟩ := manyBands (a:=a) (bands W t) _ pos pq _ n (large A)
    (fun z hz => grid pa py pq qt hz.1 hz.2.1)
  have ex (i : ↥S) : ∃ k : ℕ, k*log p ∈ Set.Icc (a+i.val*t) (a+i.val*t+t) ∧
      good p q H ε k (second p q m k) := by
    obtain ⟨⟨x,y⟩,⟨⟨_,xw⟩,⟨ly,uy⟩,f⟩,⟨lx,ux⟩,⟨lo,hi⟩⟩ := cells i i.property
    dsimp only at lx ux ly uy lo hi f xw
    have le : (i.val:ℝ)*t+t ≤ W := by
      have u : i.val+1 ≤ ⌊W/t⌋₊ := mem_range.mp (sub i.property)
      have v := (Nat.cast_le (α:=ℝ)).mpr u
      rw [Nat.cast_succ] at v
      have w : 0 ≤ W := by linarith [show (0:ℝ) ≤ i.val*t by positivity]
      have h := (le_div_iff₀ pos).mp (v.trans (Nat.floor_le (div_nonneg w pos.le)))
      linarith
    have p0 : (0:ℝ) ≤ i.val*t := by positivity
    apply ok m _ _ x y (a+W) (Y+D) (by linarith) (by linarith) (by linarith)
      (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith) (by linarith) ⟨lx,ux⟩
    · exact fun k hk => includePairs m hm k ⟨by linarith [hk.1],by linarith [hk.2]⟩
    simpa using f
  choose k hk g using ex
  have sep (i j : ↥S) (h : i.val < j.val) : k i*log p+19*t ≤ k j*log p := by
    have b : (i.val:ℝ)+20 ≤ j.val := by exact_mod_cast sp _ i.property _ j.property h
    linarith [(hk i).2,(hk j).1,mul_le_mul_of_nonneg_right b pos.le]
  have mono : StrictMono k := by
    intro i j h
    exact_mod_cast (lt_of_mul_lt_mul_right (by linarith [sep i j h] : (k i:ℝ)*log p < k j*log p) pp.le)
  refine ⟨m,hm,univ.image k,by simp [card_image_of_injective _ mono.injective,num],?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    obtain ⟨⟨x,y⟩,⟨⟨_,u⟩,_⟩,⟨l,_⟩,_⟩ := cells i i.property
    dsimp only at u l
    exact ⟨⟨by linarith [(hk i).1,show (0:ℝ) ≤ i.val*t by positivity],by linarith [(hk i).2]⟩,g i⟩
  intro i hi j hj h
  obtain ⟨u,_,rfl⟩ := mem_image.mp hi
  obtain ⟨v,_,rfl⟩ := mem_image.mp hj
  exact sep u v (mono.lt_iff_lt.mp h)
