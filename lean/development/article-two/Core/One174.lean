import Core.OneDiv174
noncomputable section
namespace II174
open II106 II150 II155 Polynomial
variable {k : Type} [Field k] {l q : ℕ} [hp : Fact l.Prime] [CharP k l]
    {I : Type} {G : I → Type} (t : Data l q I G) (test : tests k t) (w : Setup k q)

private theorem compareCob (D : kˣ → ℚ) (u : kˣ →₀ ℚ) (c : ℚ) (e : ∀ y, c*D y = u (y^q) - u y)
    (cn : c ≠ 0) : cob q D := by
  refine ⟨c⁻¹ • u,fun y => ?_⟩
  simp only [Finsupp.smul_apply,smul_eq_mul,← mul_sub,← e]
  rw [inv_mul_cancel_left₀ cn]

include test in
omit hp [CharP k l] in
private theorem compare (i : I) (m : ℕ) (j : I) (n : ℕ)
    (hm : valid l q m) (hn : valid l q n) (r s : ℕ) (u : kˣ →₀ ℚ)
    (e : ∀ y : kˣ, (r:ℚ)*divA t i m y - (s:ℚ)*divA t j n y = u (y^q)-u y) :
    r = s ∧ (0 < r → (i,m) = (j,n)) := by
  by_cases same : (i,m) = (j,n)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    refine ⟨?_,fun _ => rfl⟩
    by_contra ne
    apply test.2.1 i m hm
    exact compareCob _ u ((r:ℚ)-s) (fun y => by rw [sub_mul,e]) (sub_ne_zero.mpr (by exact_mod_cast ne))
  by_cases hr : r = 0
  · subst r
    by_cases hs : s = 0
    · exact ⟨hs.symm,by simp⟩
    exfalso
    apply test.2.1 j n hn
    refine compareCob _ u (-(s:ℚ)) ?_ (neg_ne_zero.mpr (by exact_mod_cast hs))
    intro y
    simpa using e y
  by_cases hs : s = 0
  · subst s
    exfalso
    apply test.2.1 i m hm
    exact compareCob _ u (r:ℚ) (fun y => by simpa using e y) (by exact_mod_cast hr)
  exfalso
  apply test.2.2.1 i m j n hm hn same ((s:ℚ)/r) (by positivity)
  have rn : (r:ℚ) ≠ 0 := by exact_mod_cast hr
  refine compareCob _ u (r:ℚ) ?_ rn
  intro y
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ rn,e]

omit hp [CharP k l] in
theorem liftWeight (p : Polynomial k) (m : ℕ) :
    II155.i k (embed k (expand k m p)) = p.eval₂ w.world.c (w.world.x^m) := by
  rw [lift_emb,expand_eq_comp_X_pow,eval₂_comp,eval₂_pow,eval₂_X]
  rfl

omit hp [CharP k l] in
theorem weight_ne (p : Polynomial ℚ) (pn : red k p ≠ 0) (m : ℕ) (hm : 0 < m) :
    weightAt w.world m p ≠ 0 := by
  rw [weightAt,← liftWeight]
  exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ embInj).mpr ((expand_ne_zero hm).mpr pn))

include test in
omit hp [CharP k l] in
theorem weights (i : I) (m : ℕ) (hm : valid l q m) :
    weightAt w.world m (t.A i) ≠ 0 ∧ weightAt w.world m (t.B i) ≠ 0 ∧
    weightAt w.world m (t.D i) ≠ 0 := by
  have e := test.1 i
  simp only [ne_eq,mul_eq_zero,not_or] at e
  exact ⟨weight_ne w _ e.1.1 _ hm.1,weight_ne w _ e.1.2 _ hm.1,weight_ne w _ e.2 _ hm.1⟩

omit hp [CharP k l] in
private theorem cobord (hq : 0 < q) (qn : (q:k) ≠ 0)
    (f : O k) (hf : f ≠ 0) (r : RatFunc k) (rn : r ≠ 0) (he : w.σ f/f = II155.i k r) :
    cob q (fun y : kˣ => ord r y) := by
  obtain ⟨z,N,zn,npos,h⟩ := normStep (sub k hq) w.σ (sub_comm w hq)
    f (Algebra.IsIntegral.isIntegral f) hf r rn ((div_eq_iff hf).mp he)
  refine compareCob _ (ord z) (N:ℚ) ?_ (by positivity)
  intro y
  rw [← ord_sub hq qn z zn,h,ord_mul _ _ (pow_ne_zero _ rn) zn,ord_pow r rn,add_sub_cancel_right]
include test in
theorem k1 (cop : Nat.Coprime q l) (i : I) (m : ℕ) (j : I) (n : ℕ)
    (hm : valid l q m) (hn : valid l q n) (f : O k) (hf : f ≠ 0)
    (γ : k) (hγ : γ ≠ 0) (r s : ℕ)
    (e : w.world.σ f/f = w.world.c γ *
      (weightAt w.world m (t.A i)^r / weightAt w.world n (t.A j)^s)) :
    r = s ∧ (0 < r → (i,m) = (j,n)) := by
  let A := red k (t.A i)
  let B := red k (t.A j)
  let P := expand k m A
  let Q := expand k n B
  have an : A ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (test.1 i))
  have bn : B ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (test.1 j))
  have pn : P ≠ 0 := (expand_ne_zero hm.1).mpr an
  have dn : Q ≠ 0 := (expand_ne_zero hn.1).mpr bn
  have cn : C γ ≠ 0 := by simp [hγ]
  have num := mul_ne_zero cn (pow_ne_zero r pn)
  have den := pow_ne_zero s dn
  have ratio : embed k (C γ * P^r) / embed k (Q^s) ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ embInj).mpr num) ((map_ne_zero_iff _ embInj).mpr den)
  have eq : w.σ f/f = II155.i k (embed k (C γ * P^r) / embed k (Q^s)) := by
    refine e.trans ?_
    have hc : II155.i k (embed k (C γ)) = w.world.c γ := by rw [lift_emb,eval₂_C]; rfl
    rw [map_div₀,map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,hc,mul_div_assoc]
    rw [show P = _ from rfl,show Q = _ from rfl,liftWeight w,liftWeight w]
    rfl
  have cast (a : ℕ) (ha : Nat.Coprime a l) : (a:k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k l]
    exact hp.out.coprime_iff_not_dvd.mp ha.symm
  obtain ⟨u,hu⟩ := cobord w (lt_of_lt_of_le (by decide : 0 < 2) w.a.pos) (cast q cop) f hf _ ratio eq
  apply compare t test i m j n hm hn r s u
  intro y
  have zero : rootMultiplicity (y:k) (C γ) = 0 := rootMultiplicity_eq_zero (by simp [IsRoot,hγ])
  rw [← hu y]; dsimp only; rw [ord_frac _ _ num den,rootMultiplicity_mul num,zero,zero_add,
    root_pow _ pn,root_pow _ dn]
  unfold P Q
  rw [root_expand _ an _ y.ne_zero m (cast m (Nat.coprime_mul_iff_right.mp hm.2).2),
    root_expand _ bn _ y.ne_zero n (cast n (Nat.coprime_mul_iff_right.mp hn.2).2),
    Nat.cast_mul,Nat.cast_mul]
  rfl
end II174
