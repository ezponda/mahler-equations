import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace I4Contacto

structure Triangle where
  c : ℝ
  v : ℝ
  leg : ℝ

def Inside (T : Triangle) (w v : ℝ) :=
  T.c < w ∧ |v-T.v| < T.leg - (w-T.c)

def Strip (T : Triangle) (t w v : ℝ) :=
  0 < T.c-w ∧ t-T.leg < T.c-w ∧ T.c-w < t ∧
  |v-T.v| < T.leg - (T.c-w)

def Separate (A B : Triangle) :=
  ∀ w v, Inside A w v → Inside B w v → False

lemma overlap {A B : Triangle} {w x y : ℝ}
    (a : A.c ≤ w) (b : B.c ≤ w)
    (u : |x-A.v| < A.leg - (w-A.c)) (v : |y-B.v| < B.leg - (w-B.c))
    (cross : |A.v-B.v| < A.leg - (w-A.c) + (B.leg - (w-B.c))) :
    ¬Separate A B := by
  intro sep
  rw [abs_lt] at u v cross
  let l := max (A.v-(A.leg-(w-A.c))) (B.v-(B.leg-(w-B.c)))
  let r := min (A.v+(A.leg-(w-A.c))) (B.v+(B.leg-(w-B.c)))
  have gap : l < r := by
    unfold l r
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    constructor <;> constructor <;> linarith
  have al := le_max_left (A.v-(A.leg-(w-A.c))) (B.v-(B.leg-(w-B.c)))
  have bl := le_max_right (A.v-(A.leg-(w-A.c))) (B.v-(B.leg-(w-B.c)))
  have ar := min_le_left (A.v+(A.leg-(w-A.c))) (B.v+(B.leg-(w-B.c)))
  have br := min_le_right (A.v+(A.leg-(w-A.c))) (B.v+(B.leg-(w-B.c)))
  apply sep (w+(r-l)/4) ((l+r)/2)
  all_goals
    unfold Inside
    rw [abs_lt]
    unfold l r at *
    constructor
    · linarith
    · constructor <;> linarith

theorem stripDisjoint {A B : Triangle} (sep : Separate A B) (ord : A.c ≤ B.c)
    {t w v : ℝ} (a : Strip A t w v) (b : Strip B t w v) : False := by
  obtain ⟨ha,la,ta,xa⟩ := a
  obtain ⟨hb,lb,tb,xb⟩ := b
  have ra := abs_nonneg (v-A.v)
  have rb := abs_nonneg (v-B.v)
  apply overlap (w := B.c) (x := A.v) (y := B.v) ord le_rfl _ _ _ sep
  · rw [sub_self,abs_zero]; linarith
  · rw [sub_self,abs_zero]; linarith
  · rw [abs_lt] at xa xb ⊢
    constructor <;> linarith

theorem lastTip {A B : Triangle} (sep : Separate A B)
    {t w v : ℝ} (a : Strip A t w v) (b : Inside B w v) :
    B.c+B.leg ≤ A.c ∧ B.c+B.leg-w < t := by
  obtain ⟨ha,_,ta,xa⟩ := a
  obtain ⟨hb,xb⟩ := b
  suffices h : B.c+B.leg ≤ A.c by exact ⟨h,by linarith⟩
  by_contra! h
  apply overlap (w := A.c) (x := A.v) (y := B.v) le_rfl (by linarith) _ _ _ sep
  · have := abs_nonneg (v-A.v)
    rw [sub_self,abs_zero]; linarith
  · rw [sub_self,abs_zero]; linarith
  · rw [abs_lt] at xa xb ⊢
    constructor <;> linarith

def Negative (T : Triangle) (w v : ℝ) :=
  w < T.c ∧ |v-T.v| < T.leg - (T.c-w)

theorem lastNegative {A B : Triangle}
    (sep : ∀ w v, Inside A w v → Negative B w v → False)
    {t w v : ℝ} (a : Strip A t w v) (b : Negative B w v) :
    B.c ≤ A.c ∧ B.c-w < t := by
  obtain ⟨ha,_,ta,xa⟩ := a
  obtain ⟨hb,xb⟩ := b
  suffices h : B.c ≤ A.c by exact ⟨h,by linarith⟩
  by_contra! h
  let d := min (A.c-w) (B.c-A.c) / 2
  have pos : 0 < d := half_pos (lt_min ha (by linarith))
  have da : d < A.c-w := by unfold d; linarith [min_le_left (A.c-w) (B.c-A.c)]
  have db : d < B.c-A.c := by unfold d; linarith [min_le_right (A.c-w) (B.c-A.c)]
  apply sep (A.c+d) v
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

theorem stripContained {A : Triangle} {t w v R : ℝ}
    (box : A.leg + |A.v| ≤ A.c) (top : A.c+A.leg ≤ R)
    (a : Strip A t w v) : |v| < w ∧ w < R := by
  obtain ⟨ha,_,_,xa⟩ := a
  have := abs_nonneg (v-A.v)
  rw [abs_lt] at xa ⊢
  constructor
  · constructor <;> linarith [le_abs_self A.v,neg_le_abs A.v]
  · linarith
