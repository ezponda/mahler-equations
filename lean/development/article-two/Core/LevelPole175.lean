import Core.Level175
import Core.Order175
noncomputable section
namespace II175
open II106 II174
variable {C : Type} [Field C] {q l : ℕ}

private def feedback (q l : ℕ) (A B : Polynomial C) (f : RatFunc C) :=
  rf A * sig q f + rf B * (sig q f)^l

variable {A B : Polynomial C} (an : A ≠ 0) (bn : B ≠ 0)
    (hq : 0 < q) (qn : (q:C) ≠ 0) (hl : 1 < l) {f : RatFunc C} (fn : f ≠ 0)

include hq qn fn in
private theorem weightOrder {P : Polynomial C} (pn : P ≠ 0) (x : Cˣ) (l : ℕ) :
    ord (rf P * (sig q f)^l) x = (P.rootMultiplicity (x:C) : ℚ) + (l:ℚ) * ord f (x^q) := by
  have n : sig q f ≠ 0 := by rw [sigEq hq]; exact (map_ne_zero_iff _ (II174.sub C hq).injective).mpr fn
  have p : rf P ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective C)).mpr pn
  rw [ord_mul _ _ p (pow_ne_zero _ n),ordRF,ord_pow _ n,ordSig hq qn]

include an bn hq qn fn in
private theorem regularFeed (l : ℕ) (x : Cˣ) (reg : 0 ≤ ord f (x^q)) :
    0 ≤ ord (feedback q l A B f) x := by
  have a := weightOrder hq qn fn an x 1
  rw [pow_one] at a
  apply regAdd
  · rw [a]; positivity
  · rw [weightOrder hq qn fn bn]; positivity

include an bn hq qn hl fn in
private theorem poleFeed (x : Cˣ) (pole : Pole f (x^q)) (unit : B.eval (x:C) ≠ 0) :
    ord (feedback q l A B f) x = (l:ℚ) * ord f (x^q) ∧ (l:ℚ) * ord f (x^q) < ord f (x^q) := by
  unfold Pole at pole
  have a := weightOrder hq qn fn an x 1
  have b := weightOrder hq qn fn bn x l
  rw [pow_one,Nat.cast_one,one_mul] at a
  rw [Polynomial.rootMultiplicity_eq_zero (show ¬B.IsRoot (x:C) from unit),Nat.cast_zero,zero_add] at b
  have lt : (l:ℚ) * ord f (x^q) < ord f (x^q) := by
    have h : (1:ℚ) < l := by exact_mod_cast hl
    nlinarith
  have lt' := lt.trans_le (le_add_of_nonneg_left (Nat.cast_nonneg (A.rootMultiplicity (x:C))))
  unfold feedback
  rw [add_comm,domAdd (b.trans_lt (lt.trans pole)) (b.trans_lt (lt'.trans_eq a.symm))]
  exact ⟨b,lt⟩

private theorem poleTransfer {G f T : RatFunc C} {x : Cˣ}
    (eq : f - T = G) (reg : 0 ≤ ord G x) (neg : ord T x < 0) : ord f x = ord T x := by
  have H := domAdd neg (neg.trans_le reg)
  rw [add_comm,← eq,sub_add_cancel] at H
  exact H

variable {j : ℕ} {G : RatFunc C} (pat : Pattern l q A B j G)
    (bj : B.eval 1 ≠ 0) (eq : f - feedback q l A B f = G)

include an bn hq qn hl fn bj eq in
private theorem atOne (pole : Pole f 1) :
    ord G 1 = (l:ℚ) * ord f 1 ∧ Pole G 1 := by
  have H := poleFeed an bn hq qn hl fn 1 (by simpa using pole) (by simpa using bj)
  rw [one_pow] at H
  have neg := H.1.trans_lt (H.2.trans pole)
  have he : ord G 1 = ord (feedback q l A B f) 1 := by
    rw [← eq,← ordNeg,neg_sub,domSub neg (H.1.trans_lt H.2)]
  exact ⟨he.trans H.1,he.trans_lt neg⟩

include an bn hq qn hl fn bj eq pat in
private theorem positiveLevel (hj : 0 < j) : ∃ y, Level q j y ∧ Pole f y := by
  have lower (k : ℕ) (hk : k < j) (y : Cˣ) (hy : Level q k y) : 0 ≤ ord f y := by
    induction k generalizing y with
    | zero =>
      rw [levelZero hy]
      by_contra! p
      exact pat.2.1 0 hj.ne _ (levelOne q) (atOne an bn hq qn hl fn bj eq p).2
    | succ k ih =>
      have reg := regularFeed an bn hq qn fn l y (ih (by omega) _ (levelDown hy))
      have gr : 0 ≤ ord G y := le_of_not_gt (pat.2.1 _ hk.ne y hy)
      exact (sub_eq_iff_eq_add.mp eq).symm ▸ regAdd gr reg
  obtain ⟨y,hy,p⟩ := pat.1
  refine ⟨y,hy,?_⟩
  have reg : 0 ≤ ord f (y^q) := by
    cases j with
    | zero => omega
    | succ j => exact lower j (by omega) _ (levelDown hy)
  by_contra h
  have hf : 0 ≤ ord f y := le_of_not_gt h
  have g := regSub hf (regularFeed an bn hq qn fn l y reg)
  rw [eq] at g
  exact not_lt_of_ge g p

include an bn hq qn hl fn bj eq in
private theorem zeroLevel (p : Pattern l q A B 0 G) : ∃ y, Level q 1 y ∧ Pole f y := by
  obtain ⟨x,hx,hp⟩ := p.1
  rw [levelZero hx] at hp
  have pole : Pole f 1 := by
    by_contra h
    have r : 0 ≤ ord f 1 := le_of_not_gt h
    have g := regSub r (regularFeed an bn hq qn fn l 1 (by rwa [one_pow]))
    rw [eq] at g
    exact not_lt_of_ge g hp
  have e := (atOne an bn hq qn hl fn bj eq pole).1
  obtain ⟨y,hy,ha,ne⟩ := p.2.2 rfl
  refine ⟨y,hy,?_⟩
  have hyq := levelZero (levelDown hy)
  have a := weightOrder hq qn fn an y 1
  have b := weightOrder hq qn fn bn y l
  rw [pow_one,hyq,Nat.cast_one,one_mul,
      Polynomial.rootMultiplicity_eq_zero (show ¬ A.IsRoot (y:C) from ha),Nat.cast_zero,zero_add] at a
  rw [hyq] at b
  have distinct : ord (rf A * sig q f) y ≠ ord (rf B * sig q f ^ l) y := by
    rw [a,b]
    intro same
    apply ne
    rw [e]
    linear_combination -(l:ℚ) * same
  have neg : ord (feedback q l A B f) y < 0 := by
    unfold feedback
    have h := a.trans_lt (show ord f 1 < 0 from pole)
    rcases lt_or_gt_of_ne distinct with hlt | hgt
    · rwa [domAdd h hlt]
    · rw [add_comm,domAdd (hgt.trans h) hgt]
      exact hgt.trans h
  exact (poleTransfer eq (le_of_not_gt (p.2.1 1 one_ne_zero y hy)) neg).trans_lt neg

include an bn hq qn hl bj eq pat in
private theorem impossiblePattern [IsAlgClosed C]
    (unit : ∀ k, max 1 j < k → ∀ y : Cˣ, Level q k y → B.eval (y:C) ≠ 0) : False := by
  have nz : f ≠ 0 := by
    intro e
    obtain ⟨y,_,p⟩ := pat.1
    unfold Pole at p
    rw [← eq,feedback,e,sigEq hq,map_zero,zero_pow (by omega : l ≠ 0),
      mul_zero,mul_zero,zero_add,sub_zero,ordZero] at p
    exact (lt_irrefl _ p)
  have no := noHighPole hq j f
  have strict : ∀ k, max 1 j ≤ k → ∀ x, Level q k x → Pole f x →
      ∀ y, Level q (k+1) y → y^q = x → ord f y < ord f x := by
    intro k hk x _ px y hy e
    subst x
    have H := poleFeed an bn hq qn hl nz y px (unit _ (by omega) y hy)
    have neg := H.1.trans_lt (H.2.trans px)
    have reg : 0 ≤ ord G y := le_of_not_gt (pat.2.1 _ (by omega : k+1 ≠ j) y hy)
    exact (poleTransfer eq reg neg).trans_lt (H.1.trans_lt H.2)
  by_cases hj : j = 0
  · subst j
    obtain ⟨y,hy,p⟩ := zeroLevel an bn hq qn hl nz bj eq pat
    exact no strict 1 (by omega) y hy p
  · obtain ⟨y,hy,p⟩ := positiveLevel an bn hq qn hl nz pat bj eq (Nat.pos_of_ne_zero hj)
    exact no strict j (by omega) y hy p

theorem h3 [IsAlgClosed C] [hp : Fact l.Prime] [CharP C l] {I : Type} {D : I → Type}
    (t : Data l q I D) (i : I) (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (an : red C (t.A i) ≠ 0) (bn : red C (t.B i) ≠ 0) (h : H3 C t i)
    (s : Finset (D i)) (r : D i → C) (nz : ∃ g ∈ s, r g ≠ 0) :
    ¬ ∃ f : RatFunc C, f.denom.eval 0 ≠ 0 ∧ f.num.eval 0 = 0 ∧
      f - rf (red C (t.A i)) * sig q f - rf (red C (t.B i)) * (sig q f)^l =
        ∑ g ∈ s, rf (Polynomial.C (r g) * red C (t.p i g)) /
          rf ((1-Polynomial.X^(t.a i g))^(t.b i g)) := by
  rintro ⟨f,_,_,e⟩
  obtain ⟨b,j,unit,p⟩ := h
  have qn : (q:C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff C l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  have E : f - feedback q l (red C (t.A i)) (red C (t.B i)) f = Combo C t i s r := by
    rw [feedback,← sub_sub]; exact e
  exact impossiblePattern an bn (by omega) qn hp.out.one_lt (p s r nz) b E unit

end II175
