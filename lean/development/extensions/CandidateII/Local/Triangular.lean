import CandidateII.Local.Diagonal

/-!
# The scalar and positive rows of the map of the article (Article II, Lemma 3.4, `norm:diag`)

See `CandidateII.Local.Diagonal` for the printed statement, the notation and the meaning of "modulo polynomials in the
preceding variables".

* `row_difference`: a row before the change by the Moore matrix.
* `main_row`: a row after the change, for `Φ` and for `L` (`linearMap`).
* `scalar_row`: at `j = 0` the main terms are `a^{ℓ^s} Y_{ν,l,s} + b^{ℓ^s} Y_{ν,l,s}^ℓ + d_0^{ℓ^s} Y_{ν,l-1,s}`, with
  `Y_{ν,-1,s} = 0`, and only scalar variables of lower level occur otherwise.
* `positive_row`: at `j > 0` the main term is `(q^j a)^{ℓ^s} Y_{ν,l,s}`; the other inputs are the predecessor
  `Y_{ν,l-1,s}` in the chain, the variables of the same level and lower order, and those of lower level.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II150 II151 II153 II154 II155 II156 II119 II159 II161 II162 II164 II166 II169
open II108 hiding idx
open II157 hiding col
open II168 hiding mix move
open Finset MvPolynomial
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)

/-- The value `P̄_c(x^m)` in `Ω` of a polynomial of the data at the site `(c, m)` of a coordinate. -/
def siteValue (C : Type) [Field C] (P : I → Polynomial ℚ) (k : Key g) : O C :=
  II155.i C (wt C (g.columns.site (col g.columns k)) (P (g.columns.block (col g.columns k)).1))

omit [CharZero K] [Algebra (ZMod l) C] in
theorem siteValue_eq (w : Setup C q) (P : I → Polynomial ℚ) (k : Key g) :
    siteValue g C P k =
      weightAt w.world (g.columns.site (col g.columns k)) (P (g.columns.block (col g.columns k)).1) := by
  rw [siteValue, wt, Polynomial.hom_eval₂, map_pow]
  rfl

omit [Algebra (ZMod l) C] in
theorem siteValue_move (P : I → Polynomial ℚ) (k : Key g) (v : V d) :
    siteValue g C P (move g a gp k v) = siteValue g C P k := by
  obtain ⟨b, s, _⟩ := sib_fields g a gp (col g.columns k) (v, (II159.pos g a gp (col g.columns k)).2)
  unfold siteValue
  rw [col_move, shift, b, s]

/-- The coordinate one position before in the same chain, at the same level. -/
def previous (k : Key g) (h : 0 < (II159.pos g a gp (col g.columns k)).2.val) : Key g :=
  g.columns.index.symm ⟨down g a gp (col g.columns k) h, ⟨lev g.columns k, by
    unfold down
    rw [(sib_fields g a gp _ _).2.2.2.1]
    exact (g.columns.index k).2.isLt⟩⟩

theorem col_previous (k : Key g) (h : 0 < (II159.pos g a gp (col g.columns k)).2.val) :
    col g.columns (previous g a gp k h) = down g a gp (col g.columns k) h := by
  unfold col previous
  rw [Equiv.apply_symm_apply]

theorem lev_previous (k : Key g) (h : 0 < (II159.pos g a gp (col g.columns k)).2.val) :
    lev g.columns (previous g a gp k h) = lev g.columns k := by
  unfold lev previous
  rw [Equiv.apply_symm_apply]

theorem order_previous (k : Key g) (h : 0 < (II159.pos g a gp (col g.columns k)).2.val) :
    g.columns.order (col g.columns (previous g a gp k h)) = g.columns.order (col g.columns k) := by
  rw [col_previous]
  exact (sib_fields g a gp _ _).2.2.1

theorem pos_move (k : Key g) (v : V d) : II159.pos g a gp (col g.columns (move g a gp k v)) =
    (v, (II159.pos g a gp (col g.columns k)).2) := by
  rw [col_move, shift]
  exact (sib_fields g a gp _ _).2.2.2.2

/-- The predecessor in the chain and the change of the index on the `V`-factor commute. -/
theorem down_shift (i : Fin g.columns.count) (v : V d) (h : 0 < (II159.pos g a gp i).2.val)
    (h' : 0 < (II159.pos g a gp (shift g a gp i v)).2.val) :
    down g a gp (shift g a gp i v) h' = shift g a gp (down g a gp i h) v := by
  have e' : II159.pos g a gp (down g a gp i h) = _ := (sib_fields g a gp _ _).2.2.2.2
  have R : shift g a gp (down g a gp i h) v = sibling g a gp i (v,
      ⟨(II159.pos g a gp i).2.val - 1, (Nat.sub_le _ _).trans_lt (II159.pos g a gp i).2.isLt⟩) := by
    unfold shift
    rw [e']
    unfold down
    rw [sib_sib]
  rw [R]
  unfold down
  simp only [shift_pos]
  unfold shift
  rw [sib_sib]

theorem idx_previous (k : Key g) (h : 0 < (II159.pos g a gp (col g.columns k)).2.val) :
    idx g a gp (previous g a gp k h) = idx g a gp k := by
  rw [idx, col_previous, down, (sib_fields g a gp _ _).2.2.2.2]
  rfl

theorem previous_move (k : Key g) (v : V d) (h : 0 < (II159.pos g a gp (col g.columns k)).2.val)
    (h' : 0 < (II159.pos g a gp (col g.columns (move g a gp k v))).2.val) :
    previous g a gp (move g a gp k v) h' = move g a gp (previous g a gp k h) v := by
  apply keyext g.columns
  · have key : ∀ i (h1 : 0 < (II159.pos g a gp i).2.val), i = shift g a gp (col g.columns k) v →
        down g a gp i h1 = shift g a gp (down g a gp (col g.columns k) h) v := by
      rintro _ h1 rfl
      exact down_shift g a gp _ v h h1
    rw [col_previous g a gp (move g a gp k v) h', col_move g a gp (previous g a gp k h) v, col_previous g a gp k h]
    exact key _ _ (col_move g a gp k v)
  · rw [lev_move, lev_previous, lev_previous, lev_move]

/-- The variable `Y_{ν,l-1,s}`, zero for `l = 0`. -/
def previousValue {A : Type} [Zero A] (x : Key g → A) (k : Key g) : A :=
  if h : 0 < (II159.pos g a gp (col g.columns k)).2.val then x (previous g a gp k h) else 0

theorem mix_previous {w : Setup C q} (f : Frame d w) (x : Key g → O C) (k : Key g) :
    previousValue g a gp (mix g a gp f x) k =
      ∑ v, f.B (lev g.columns k) (idx g a gp k) v * previousValue g a gp x (move g a gp k v) := by
  by_cases h : 0 < (II159.pos g a gp (col g.columns k)).2.val
  · have h' (v : V d) : 0 < (II159.pos g a gp (col g.columns (move g a gp k v))).2.val := by
      rw [pos_move]
      exact h
    simp only [previousValue, dite_eq_left h, dite_eq_left (h' _), mix, changeV, lev_previous, idx_previous,
      previous_move g a gp k _ h]
  · have h' (v : V d) : ¬ 0 < (II159.pos g a gp (col g.columns (move g a gp k v))).2.val := by
      rw [pos_move]
      exact h
    simp only [previousValue, dite_eq_right h, dite_eq_right (h' _), mul_zero, sum_const_zero]

variable (r : LocalRows C g.columns.dim) (rep : Represents g a gp r) (w : Setup C q) [CharP C l]

omit [CharZero K] [CharP C l] in
/-- `vec` at the place of a coordinate. -/
theorem vec_at {A : Type} [CommRing A] (x : Key g → A) (k : Key g) :
    (vec g.columns x (col g.columns k)).coeff (lev g.columns k) = x k := by
  rw [vec, WittVector.coeff_mk, dite_eq_left (g.columns.index k).2.isLt]
  exact congrArg x (g.columns.index.symm_apply_apply k)

include rep in
/-- A row of `Φ` minus its value at the preceding variables, on points over `Ω`. -/
theorem row_eval (x : Key g → O C) (k : Key g) :
    act (II155.i C) r x k - act (II155.i C) r (earlyPart g.columns (col g.columns k) (lev g.columns k) x) k =
      ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.A k) ^ l ^ lev g.columns k * x k +
        ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k *
          previousValue g a gp x k +
        if g.columns.order (col g.columns k) = 0 then
          ∑ v, (II168.mat d w (idx g a gp k) v ^ l ^ lev g.columns k * siteValue g C t.B k ^ l ^ lev g.columns k) *
            x (move g a gp k v) ^ l
        else 0 := by
  have E := jump g a gp (col g.columns k) (lev g.columns k) r rep (g.columns.index k).2.isLt
  dsimp only at E
  rw [show g.columns.index.symm ⟨col g.columns k, ⟨lev g.columns k, (g.columns.index k).2.isLt⟩⟩ = k from
    g.columns.index.symm_apply_apply k] at E
  have H := congrArg (eval₂Hom (II155.i C) x) E
  rw [map_sub, eval_early, map_add, map_add, map_mul, eval₂Hom_C, eval_cell, vec_at] at H
  have h1 (P : I → Polynomial ℚ) : II155.i C ((wt C (g.columns.site (col g.columns k))
      (P (g.columns.block (col g.columns k)).1) * (q : RatFunc C) ^ g.columns.order (col g.columns k)) ^
        l ^ lev g.columns k) =
      ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C P k) ^ l ^ lev g.columns k := by
    rw [map_pow, map_mul, map_pow, map_natCast, mul_comm]
    rfl
  have h2 : eval₂Hom (II155.i C) x (if h : 0 < (II159.pos g a gp (col g.columns k)).2.val then
      MvPolynomial.C ((wt C (g.columns.site (col g.columns k)) (t.D (g.columns.block (col g.columns k)).1) *
        (q : RatFunc C) ^ g.columns.order (col g.columns k)) ^ l ^ lev g.columns k) *
          cell g.columns (down g a gp (col g.columns k) h) (lev g.columns k) C else 0) =
      ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k *
        previousValue g a gp x k := by
    by_cases h : 0 < (II159.pos g a gp (col g.columns k)).2.val
    · have e := vec_at g x (previous g a gp k h)
      rw [col_previous, lev_previous] at e
      rw [dite_eq_left h, previousValue, dite_eq_left h, map_mul, eval₂Hom_C, eval_cell, e, h1]
    · rw [dite_eq_right h, previousValue, dite_eq_right h, mul_zero, map_zero]
  have h3 : eval₂Hom (II155.i C) x (if g.columns.order (col g.columns k) = 0 then
      ∑ v, MvPolynomial.C (vmat C d (wt C (g.columns.site (col g.columns k))
        (t.B (g.columns.block (col g.columns k)).1)) (lev g.columns k) (II159.pos g a gp (col g.columns k)).1 v) *
          cell g.columns (sibling g a gp (col g.columns k) (v, (II159.pos g a gp (col g.columns k)).2))
            (lev g.columns k) C ^ l else 0) =
      if g.columns.order (col g.columns k) = 0 then
        ∑ v, (II168.mat d w (idx g a gp k) v ^ l ^ lev g.columns k * siteValue g C t.B k ^ l ^ lev g.columns k) *
          x (move g a gp k v) ^ l else 0 := by
    by_cases h : g.columns.order (col g.columns k) = 0
    · rw [ite_eq_left h, ite_eq_left h, map_sum]
      refine sum_congr rfl fun v _ => ?_
      have e := vec_at g x (move g a gp k v)
      rw [col_move, lev_move, shift] at e
      rw [map_mul, eval₂Hom_C, map_pow, eval_cell, e, vmat, map_pow, map_mul, mul_pow]
      rfl
    · rw [ite_eq_right h, ite_eq_right h, map_zero]
  rw [h1, h2, h3] at H
  exact H

/-- `x` and `y` agree in the variables that precede `k`: lower level, or the same level and lower order; in a scalar
row only scalar variables are compared. -/
def AgreeBefore (k : Key g) (x y : Key g → O C) : Prop :=
  ∀ i, Early g.columns (col g.columns k) (lev g.columns k) i →
    (g.columns.order (col g.columns k) = 0 → g.columns.order (col g.columns i) = 0) → x i = y i

include rep in
/-- Two values of a row of `Φ` before the change by the Moore matrix. -/
theorem row_difference (k : Key g) (x y : Key g → O C) (h : AgreeBefore g k x y) :
    act (II155.i C) r x k - act (II155.i C) r y k =
      ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.A k) ^ l ^ lev g.columns k * (x k - y k) +
        ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k *
          (previousValue g a gp x k - previousValue g a gp y k) +
        if g.columns.order (col g.columns k) = 0 then
          ∑ v, (II168.mat d w (idx g a gp k) v ^ l ^ lev g.columns k * siteValue g C t.B k ^ l ^ lev g.columns k) *
            (x (move g a gp k v) ^ l - y (move g a gp k v) ^ l)
        else 0 := by
  have e : act (II155.i C) r (earlyPart g.columns (col g.columns k) (lev g.columns k) x) k =
      act (II155.i C) r (earlyPart g.columns (col g.columns k) (lev g.columns k) y) k := by
    by_cases ho : g.columns.order (col g.columns k) = 0
    · refine II169.support g a gp r rep w k ho _ _ fun i => ?_
      unfold earlyPart
      split
      · exact h _ (by assumption) fun _ => i.property
      · rfl
    · congr 1
      funext i
      unfold earlyPart
      split
      · exact h _ (by assumption) fun h0 => absurd h0 ho
      · rfl
  have hx := row_eval g a gp r rep w x k
  have hy := row_eval g a gp r rep w y k
  rw [e] at hx
  have s := congrArg₂ (· - ·) hx hy
  simp only [sub_sub_sub_cancel_right] at s
  rw [s]
  by_cases ho : g.columns.order (col g.columns k) = 0
  · simp only [ite_eq_left ho, mul_sub, sum_sub_distrib]
    ring
  · simp only [ite_eq_right ho]
    ring

omit [Algebra (ZMod l) C] [CharP C l] in
theorem agree_move {k : Key g} {x y : Key g → O C} (h : AgreeBefore g k x y) (v : V d) :
    AgreeBefore g (move g a gp k v) x y := by
  intro i hi hs
  apply h i
  · unfold Early at hi ⊢
    rwa [order_move, lev_move] at hi
  · rwa [order_move] at hs

/-! ### The homogeneous map `L` -/

/-- The homogeneous part `L` of `Φ`, on points over `Ω`: `Φ(Y) = L(Y) +_W Φ(0)`. -/
def linearMap (y : Key g → O C) : Key g → O C := advance g.columns r w (w.world.σ.symm ∘ y)

omit [CharZero K] [Algebra (ZMod l) C] [CharP C l] in
theorem act_eq_plus (y : Key g → O C) :
    act (II155.i C) r y = plus g.columns (linearMap g r w y) (act (II155.i C) r 0) := by
  have e := advance_eq g r w (w.world.σ.symm ∘ y)
  rwa [show w.world.σ ∘ (w.world.σ.symm ∘ y) = y from funext fun i => w.world.σ.apply_symm_apply (y i)] at e

include rep w in
/-- A row of `Φ` takes the same value at two points that agree up to its level. -/
theorem act_congr (k : Key g) (x y : Key g → O C)
    (h : ∀ i, lev g.columns i ≤ lev g.columns k →
      (g.columns.order (col g.columns k) = 0 → g.columns.order (col g.columns i) = 0) → x i = y i) :
    act (II155.i C) r x k = act (II155.i C) r y k := by
  have e := row_difference g a gp r rep w k x y fun i hi hs => h i (by
    rcases hi with hi | hi
    · exact hi.le
    · exact hi.1.le) hs
  have e1 : previousValue g a gp x k = previousValue g a gp y k := by
    unfold previousValue
    split
    · exact h _ (lev_previous g a gp k _).le fun h0 => (order_previous g a gp k _).trans h0
    · rfl
  have e2 (v : V d) : x (move g a gp k v) = y (move g a gp k v) :=
    h _ (lev_move g a gp k v).le fun h0 => (order_move g a gp k v).trans h0
  rw [h k le_rfl id, e1] at e
  simp only [e2, sub_self, mul_zero, sum_const_zero, ite_self, add_zero] at e
  exact sub_eq_zero.mp e

omit [CharZero K] [Algebra (ZMod l) C] [CharP C l] in
/-- Difference of two Witt sums at a coordinate, when the first summands agree below it in its column. -/
theorem plus_difference (x y z : Key g → O C) (k : Key g)
    (h : ∀ i, col g.columns i = col g.columns k → lev g.columns i < lev g.columns k → x i = y i) :
    plus g.columns x z k - plus g.columns y z k = x k - y k := by
  have low : II121.low (lev g.columns k) (vec g.columns x (col g.columns k)) =
      II121.low (lev g.columns k) (vec g.columns y (col g.columns k)) := by
    ext n
    simp only [II121.low, WittVector.coeff_mk]
    split
    · next hn =>
      have e : n < g.columns.len (col g.columns k) := hn.trans (g.columns.index k).2.isLt
      simp only [vec, WittVector.coeff_mk, dite_eq_left e]
      apply h
      · rw [col, Equiv.apply_symm_apply]
      · rw [lev, Equiv.apply_symm_apply]
        exact hn
    · rfl
  change (vec g.columns x (col g.columns k) + vec g.columns z (col g.columns k)).coeff (lev g.columns k) -
    (vec g.columns y (col g.columns k) + vec g.columns z (col g.columns k)).coeff (lev g.columns k) = _
  rw [II121.add, II121.add _ (vec g.columns y _), low, vec_at, vec_at, vec_at]
  ring

include rep in
/-- Rows of `L` and of `Φ` have the same differences. -/
theorem linear_difference (k : Key g) (x y : Key g → O C) (h : AgreeBefore g k x y) :
    linearMap g r w x k - linearMap g r w y k = act (II155.i C) r x k - act (II155.i C) r y k := by
  have low : ∀ n, ∀ i, lev g.columns i = n → col g.columns i = col g.columns k → n < lev g.columns k →
      linearMap g r w x i = linearMap g r w y i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hc hn
      have e : act (II155.i C) r x i = act (II155.i C) r y i := act_congr g a gp r rep w i x y fun b hb hs =>
        h b (Or.inl ((hb.trans_eq hi).trans_lt hn)) (by rwa [hc] at hs)
      have D := plus_difference g (linearMap g r w x) (linearMap g r w y) (act (II155.i C) r 0) i
        fun b hb hl => ih _ (hl.trans_eq hi) b rfl (hb.trans hc) ((hl.trans_eq hi).trans hn)
      rw [← act_eq_plus, ← act_eq_plus, e, sub_self] at D
      exact (sub_eq_zero.mp D.symm)
  have D := plus_difference g (linearMap g r w x) (linearMap g r w y) (act (II155.i C) r 0) k
    fun b hb hl => low _ b rfl hb hl
  rw [← act_eq_plus, ← act_eq_plus] at D
  exact D.symm

/-! ### After the change by the Moore matrix -/

variable [CharP (O C) l] (f : Frame d w)

/-- The main terms of the row `k`: `(q^j a)^{ℓ^s} Y_{ν,l,s} + (q^j d_0)^{ℓ^s} Y_{ν,l-1,s}`, and `b^{ℓ^s} Y_{ν,l,s}^ℓ` if
`j = 0`. -/
def mainTerms (y : Key g → O C) (k : Key g) : O C :=
  ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.A k) ^ l ^ lev g.columns k * y k +
    ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k *
      previousValue g a gp y k +
    if g.columns.order (col g.columns k) = 0 then siteValue g C t.B k ^ l ^ lev g.columns k * y k ^ l else 0

include rep in
/-- **Lemma 3.4, rows.** In the coordinates given by the Moore matrix, a row of `Φ` minus its main terms takes the
same value at two points that agree in the preceding variables; the same holds for `L`. -/
theorem main_row (k : Key g) (x y : Key g → O C) (h : AgreeBefore g k x y) :
    mix g a gp f (act (II155.i C) r x) k - mix g a gp f (act (II155.i C) r y) k =
        mainTerms g a gp (mix g a gp f x) k - mainTerms g a gp (mix g a gp f y) k ∧
      mix g a gp f (linearMap g r w x) k - mix g a gp f (linearMap g r w y) k =
        mainTerms g a gp (mix g a gp f x) k - mainTerms g a gp (mix g a gp f y) k := by
  have first : mix g a gp f (act (II155.i C) r x) k - mix g a gp f (act (II155.i C) r y) k =
      mainTerms g a gp (mix g a gp f x) k - mainTerms g a gp (mix g a gp f y) k := by
    set A := ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.A k) ^ l ^ lev g.columns k with hA
    set D := ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k with hD
    set B := siteValue g C t.B k ^ l ^ lev g.columns k with hB
    have R (v : V d) := row_difference g a gp r rep w (move g a gp k v) x y (agree_move g a gp h v)
    simp only [order_move, lev_move, siteValue_move, idx_move, move_move, ← hA, ← hD, ← hB] at R
    have far (o : g.columns.order (col g.columns k) = 0) : ∑ v, f.B (lev g.columns k) (idx g a gp k) v *
        ∑ b, (II168.mat d w v b ^ l ^ lev g.columns k * B) * (x (move g a gp k b) ^ l - y (move g a gp k b) ^ l) =
        B * mix g a gp f x k ^ l - B * mix g a gp f y k ^ l := by
      have e (z : Key g → O C) : B * mix g a gp f z k ^ l = ∑ b, ∑ v, f.B (lev g.columns k) (idx g a gp k) v *
          ((II168.mat d w v b ^ l ^ lev g.columns k * B) * z (move g a gp k b) ^ l) := by
        rw [mix, changeV, sum_pow_char, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_pow, ← f.tw, sum_mul, mul_sum]
        refine sum_congr rfl fun v _ => ?_
        ring
      rw [e, e, ← sum_sub_distrib]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      ring
    have left : mix g a gp f (act (II155.i C) r x) k - mix g a gp f (act (II155.i C) r y) k =
        ∑ v, f.B (lev g.columns k) (idx g a gp k) v *
          (act (II155.i C) r x (move g a gp k v) - act (II155.i C) r y (move g a gp k v)) := by
      simp only [mix, changeV, mul_sub, sum_sub_distrib]
    have short : ∑ v, f.B (lev g.columns k) (idx g a gp k) v *
        (A * (x (move g a gp k v) - y (move g a gp k v))) = A * mix g a gp f x k - A * mix g a gp f y k := by
      simp only [mix, changeV, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    have prev : ∑ v, f.B (lev g.columns k) (idx g a gp k) v *
        (D * (previousValue g a gp x (move g a gp k v) - previousValue g a gp y (move g a gp k v))) =
        D * previousValue g a gp (mix g a gp f x) k - D * previousValue g a gp (mix g a gp f y) k := by
      simp only [mix_previous, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [left]
    simp only [R, mul_add, sum_add_distrib]
    rw [short, prev]
    unfold mainTerms
    rw [← hA, ← hD, ← hB]
    by_cases o : g.columns.order (col g.columns k) = 0
    · simp only [ite_eq_left o]
      rw [far o]
      ring
    · simp only [ite_eq_right o, mul_zero, sum_const_zero]
      ring
  refine ⟨first, Eq.trans ?_ first⟩
  simp only [mix, changeV, ← sum_sub_distrib, ← mul_sub]
  exact sum_congr rfl fun v _ => by
    rw [linear_difference g a gp r rep w (move g a gp k v) x y (agree_move g a gp h v)]

include rep in
/-- **Lemma 3.4, scalar rows.** Let `j = 0` at `k`. If `x` and `y` agree in the scalar variables of lower level, the
rows of `L` at `x` and `y` differ by the difference of
`a^{ℓ^s} Y_{ν,l,s} + b^{ℓ^s} Y_{ν,l,s}^ℓ + d_0^{ℓ^s} Y_{ν,l-1,s}`; the same holds for `Φ`. -/
theorem scalar_row (k : Key g) (hk : g.columns.order (col g.columns k) = 0) (x y : Key g → O C)
    (h : ∀ i, lev g.columns i < lev g.columns k → g.columns.order (col g.columns i) = 0 → x i = y i) :
    let row (z : Key g → O C) := siteValue g C t.A k ^ l ^ lev g.columns k * z k +
      siteValue g C t.B k ^ l ^ lev g.columns k * z k ^ l +
      siteValue g C t.D k ^ l ^ lev g.columns k * previousValue g a gp z k
    mix g a gp f (linearMap g r w x) k - mix g a gp f (linearMap g r w y) k =
        row (mix g a gp f x) - row (mix g a gp f y) ∧
      mix g a gp f (act (II155.i C) r x) k - mix g a gp f (act (II155.i C) r y) k =
        row (mix g a gp f x) - row (mix g a gp f y) := by
  intro row
  have ag : AgreeBefore g k x y := by
    intro i hi hs
    rcases hi with hi | hi
    · exact h i hi (hs hk)
    · exact absurd hi.2 (by rw [hk]; exact Nat.not_lt_zero _)
  have e (z : Key g → O C) : mainTerms g a gp z k = row z := by
    simp only [mainTerms, row, hk, pow_zero, one_mul, ite_true]
    ring
  have H := main_row g a gp r rep w f k x y ag
  rw [e, e] at H
  exact ⟨H.2, H.1⟩

include rep in
/-- **Lemma 3.4, rows of positive order.** Let `j > 0` at `k`. If `x` and `y` agree in the variables of lower level and
in those of the same level and lower order, the rows of `L` at `x` and `y` differ by the difference of
`(q^j a)^{ℓ^s} Y_{ν,l,s} + (q^j d_0)^{ℓ^s} Y_{ν,l-1,s}`; the same holds for `Φ`. So the current variable occurs only
linearly, with coefficient `(q^j a)^{ℓ^s}`, and all other inputs precede it. -/
theorem positive_row (k : Key g) (hk : 0 < g.columns.order (col g.columns k)) (x y : Key g → O C)
    (h : ∀ i, Early g.columns (col g.columns k) (lev g.columns k) i → x i = y i) :
    let row (z : Key g → O C) :=
      ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.A k) ^ l ^ lev g.columns k * z k +
      ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k *
        previousValue g a gp z k
    mix g a gp f (linearMap g r w x) k - mix g a gp f (linearMap g r w y) k =
        row (mix g a gp f x) - row (mix g a gp f y) ∧
      mix g a gp f (act (II155.i C) r x) k - mix g a gp f (act (II155.i C) r y) k =
        row (mix g a gp f x) - row (mix g a gp f y) := by
  intro row
  have e (z : Key g → O C) : mainTerms g a gp z k = row z := by
    simp only [mainTerms, row, ite_eq_right hk.ne', add_zero]
  have H := main_row g a gp r rep w f k x y fun i hi _ => h i hi
  rw [e, e] at H
  exact ⟨H.2, H.1⟩

end CandidateII.Local
