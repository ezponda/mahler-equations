import Std
/-! Section 8.3, in the original x,y coordinates. All pieces are open.
No area, countability, or integration result enters these incidence lemmas. -/
namespace Article.Reflection
open Lean.Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

structure Triangle (R : Type) where
  a : R
  b : R
  c : R

def pos (T : Triangle R) (x y : R) := x < T.a ∧ y < T.b ∧ T.c < x+y
def neg (T : Triangle R) (x y : R) := T.a < x ∧ T.b < y ∧ x+y < T.c
def leg (T : Triangle R) := T.a + T.b - T.c

/-- Reflect (x,y) back to (c-y,c-x). The depth u satisfies
0 < u < min(t,leg) and t-leg < u. -/
def strip (T : Triangle R) (t x y : R) :=
  pos T (T.c-y) (T.c-x) ∧ T.c-(x+y) < t ∧ t-leg T < T.c-(x+y)

theorem inside {T : Triangle R} {t x y : R} (h : strip T t x y) :
    T.a - leg T < x ∧ x < T.a ∧ T.b - leg T < y ∧ y < T.b ∧
    0 < T.c-(x+y) ∧ T.c-(x+y) < leg T := by
  unfold strip pos at h
  unfold leg
  grind

theorem container {T : Triangle R} {t x y L : R} (h : strip T t x y)
    (hx : leg T ≤ T.a) (hy : leg T ≤ T.b) (ht : T.a+T.b ≤ L) :
    0 < x ∧ 0 < y ∧ x+y < L ∧ leg T + leg T ≤ L := by
  have := inside h
  unfold leg at *
  grind

def Dense (R : Type) [LT R] := ∀ a b : R, a < b → ∃ z, a < z ∧ z < b

theorem betweenFour (dense : Dense R) {a b c d : R}
    (ac : a < c) (ad : a < d) (bc : b < c) (bd : b < d) :
    ∃ z, a < z ∧ b < z ∧ z < c ∧ z < d := by
  by_cases hab : a < b
  · by_cases hcd : c < d
    · obtain ⟨z,hz⟩ := dense _ _ bc
      exact ⟨z,by grind⟩
    · obtain ⟨z,hz⟩ := dense _ _ bd
      exact ⟨z,by grind⟩
  · by_cases hcd : c < d
    · obtain ⟨z,hz⟩ := dense _ _ ac
      exact ⟨z,by grind⟩
    · obtain ⟨z,hz⟩ := dense _ _ ad
      exact ⟨z,by grind⟩

theorem overlap (dense : Dense R) {T S : Triangle R} {w : R}
    (hw : T.c ≤ w) (hs : S.c ≤ w)
    (h1 : w < T.a+T.b) (h2 : w < T.a+S.b)
    (h3 : w < S.a+T.b) (h4 : w < S.a+S.b) :
    ∃ x y, pos T x y ∧ pos S x y := by
  obtain ⟨x,hx⟩ := betweenFour dense (a := w-T.b) (b := w-S.b)
    (c := T.a) (d := S.a) (by grind) (by grind) (by grind) (by grind)
  obtain ⟨y,hy⟩ := betweenFour dense (a := w-x) (b := w-x)
    (c := T.b) (d := S.b) (by grind) (by grind) (by grind) (by grind)
  exact ⟨x,y,by unfold pos; grind⟩

theorem disjointStrips (dense : Dense R) {T S : Triangle R} {t x y : R}
    (disjoint : ∀ a b, pos T a b → ¬ pos S a b)
    (h : strip T t x y) (g : strip S t x y) : False := by
  have ht := inside h
  have hs := inside g
  unfold strip pos leg at h g
  unfold leg at ht hs
  by_cases e : T.c ≤ S.c
  · obtain ⟨a,b,ha,hb⟩ := overlap dense e (show S.c ≤ S.c by grind)
      (by grind) (by grind) (by grind) (by grind)
    exact disjoint a b ha hb
  · obtain ⟨a,b,ha,hb⟩ := overlap dense (show T.c ≤ T.c by grind)
      (show S.c ≤ T.c by grind) (by grind) (by grind) (by grind) (by grind)
    exact disjoint a b ha hb

theorem positiveTip (dense : Dense R) {T S : Triangle R} {t x y : R}
    (disjoint : ∀ a b, pos T a b → ¬ pos S a b)
    (h : strip T t x y) (g : pos S x y) :
    S.a+S.b ≤ T.c ∧ S.a+S.b-(x+y) < t := by
  have ht := inside h
  unfold strip pos at h
  unfold pos at g
  suffices S.a+S.b ≤ T.c by grind
  apply Classical.byContradiction
  intro hn
  obtain ⟨a,b,ha,hb⟩ := overlap dense (show T.c ≤ T.c by grind)
    (show S.c ≤ T.c by grind) (by grind) (by grind) (by grind) (by grind)
  exact disjoint a b ha hb

theorem negativeTip (dense : Dense R) {T S : Triangle R} {t x y : R}
    (disjoint : ∀ a b, pos T a b → ¬ neg S a b)
    (h : strip T t x y) (g : neg S x y) :
    S.c ≤ T.c ∧ S.c-(x+y) < t := by
  have ht := inside h
  unfold strip pos at h
  unfold neg at g
  suffices S.c ≤ T.c by grind
  apply Classical.byContradiction
  intro hn
  obtain ⟨w,hw⟩ := betweenFour dense (a := T.c) (b := T.c)
    (c := T.a+T.b) (d := S.c) (by grind) (by grind) (by grind) (by grind)
  obtain ⟨a,ha⟩ := betweenFour dense (a := x) (b := w-T.b)
    (c := T.a) (d := w-y) (by grind) (by grind) (by grind) (by grind)
  exact disjoint a (w-a) (by unfold pos; grind) (by unfold neg; grind)
end Article.Reflection
