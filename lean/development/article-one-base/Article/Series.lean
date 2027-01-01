import Std
/-! Coefficient arguments for Sections 2 and 7.4. No analytic evaluation. -/
namespace Article.Series
open Lean.Grind
variable {K : Type} [Field K]
abbrev Series (K : Type) := Nat → K

def Before (f : Series K) (w : Nat) := ∀ n, n < w → f n = 0
def First (f : Series K) (w : Nat) := Before f w ∧ f w ≠ 0

def dilate (s : Nat) (f : Series K) (n : Nat) : K :=
  if s ∣ n then f (n/s) else 0

def rest (f : Series K) (n : Nat) : List (K × Nat) → K
  | [] => 0
  | (a,s)::tail => a * dilate s f n + rest f n tail

/-- Only the operator used to clear reduced denominators needs a nonzero
constant. The constant term of f is arbitrary. -/
theorem positiveCoefficients {f : Series K} {c : K} (hc : c ≠ 0)
    (terms : List (K × Nat)) (hs : ∀ t ∈ terms, 1 < t.2)
    (eq : ∀ n, 0 < n → c * f n + rest f n terms = 0) :
    ∀ n, 0 < n → f n = 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have zero (ts : List (K × Nat)) (ht : ∀ t ∈ ts, 1 < t.2) : rest f n ts = 0 := by
      induction ts with
      | nil => rfl
      | cons t ts h =>
        obtain ⟨a,s⟩ := t
        have h1 : 1 < s := ht (a,s) (by simp)
        have h2 := h (fun u hu => ht u (by simp [hu]))
        rw [rest,h2,dilate]
        split
        next hd =>
          rw [ih _ (Nat.div_lt_self hn h1) (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega))]
          grind
        next => grind
    have e := eq n hn
    rw [zero terms hs] at e
    grind

def partialSum (a : Nat → K) : Nat → K
  | 0 => 0
  | m+1 => partialSum a m + a m

def prod (f g : Series K) (n : Nat) : K :=
  partialSum (fun i => f i * g (n-i)) (n+1)

theorem sparse (a : Nat → K) (j m : Nat) (h : ∀ i, i < m → i ≠ j → a i = 0) :
    partialSum a m = if j < m then a j else 0 := by
  induction m with
  | zero => simp [partialSum]
  | succ m ih =>
    rw [partialSum, ih (fun i hi => h i (by omega))]
    by_cases e : m = j
    · subst m
      simp only [Nat.lt_irrefl,if_false,Nat.lt_succ_self,if_true]
      grind
    · rw [h m (by omega) e]
      split <;> split <;> grind

theorem productBefore {g : Series K} {w : Nat} (h : Before g w) (f : Series K) :
    Before (prod f g) w := by
  intro n hn
  unfold prod
  rw [sparse _ (n+1) _ (by
    intro i _ _
    rw [h (n-i) (by omega)]
    grind),if_neg (Nat.lt_irrefl _)]

theorem productFirst {f g : Series K} {a b : Nat} (hf : First f a) (hg : First g b) :
    First (prod f g) (a+b) := by
  have off (n : Nat) (hn : n ≤ a+b) (i : Nat) (hi : i < n+1) (hne : i ≠ a) :
      f i * g (n-i) = 0 := by
    by_cases h : i < a
    · rw [hf.1 i h]; grind
    · rw [hg.1 (n-i) (by omega)]; grind
  constructor
  · intro n hn
    unfold prod
    rw [sparse _ a _ (off n (by omega))]
    split
    · rw [hg.1 (n-a) (by omega)]; grind
    · rfl
  · unfold prod
    rw [sparse _ a _ (off _ (Nat.le_refl _)),if_pos (by omega),Nat.add_sub_cancel_left]
    have := hf.2
    have := hg.2
    grind

/- A list of pairs records (multiplier, rotated equation).
The identity used in the theorem below is in R before applying ev. -/
variable {R : Type} [CommRing R]

def combination : List (R × R) → R
  | [] => 0
  | (q,p)::tail => q * p + combination tail

structure Evaluation (R K : Type) [CommRing R] [Field K] where
  ev : R → Series K
  zero : ∀ n, ev 0 n = 0
  add : ∀ x y n, ev (x+y) n = ev x n + ev y n
  mul : ∀ x y, ev (x*y) = prod (ev x) (ev y)

theorem combinationBefore (e : Evaluation R K) (ts : List (R × R)) {w : Nat}
    (h : ∀ t ∈ ts, Before (e.ev t.2) w) : Before (e.ev (combination ts)) w := by
  induction ts with
  | nil => exact fun n _ => e.zero n
  | cons t ts ih =>
    obtain ⟨q,p⟩ := t
    intro n hn
    have h1 : Before (e.ev p) w := h (q,p) (by simp)
    have h2 := ih (fun u hu => h u (by simp [hu]))
    rw [combination,e.add,e.mul,productBefore h1 _ n hn,h2 n hn]
    grind

theorem minorBound (e : Evaluation R K) (ts : List (R × R)) {D P : R}
    {a b w A B H : Nat} (identity : D * P = combination ts)
    (rotations : ∀ t ∈ ts, Before (e.ev t.2) w)
    (hD : First (e.ev D) a) (hP : First (e.ev P) b)
    (boundD : a ≤ A*(H+1)) (boundP : b ≤ B*(H+1)) :
    w ≤ (A+B)*(H+1) := by
  have low := combinationBefore e ts rotations
  rw [← identity,e.mul] at low
  have nz := (productFirst hD hP).2
  rw [Nat.add_mul]
  apply Nat.le_of_not_gt
  intro h
  exact nz (low _ (by omega))
end Article.Series
