import CandidateII.Local.FiniteMap

/-!
# The rows in the coordinates of the article (Article II, Lemma 3.4, `norm:diag`)

In the article the change of coordinates is the Witt matrix `[M]`, the entrywise Teichmüller lift of the Moore matrix
`M = (η_ν^{ℓ^i})`, acting on the `V`-factor of each reduced Witt column. `scalar_row` and `positive_row` use the change
by `M^{(ℓ^s)}` on the coordinates of level `s`. This module passes to `[M]`.

* `moore_frame`: the matrices `f.B s` can be taken to be `M^{(ℓ^s)}` with `M` the Moore matrix.
* `wittChange g a gp f x`: the coordinates of `[M] · x`.
* `wittChange_bijective`: it is a change of coordinates, on the points over `Ω`.
* `scalar_row_witt`, `positive_row_witt`: **Lemma 3.4, rows**, for `L` and `Φ` in the new coordinates. The point with new
  coordinates `Y = [M] x` is sent to `[M] L(x)`. "Modulo polynomials in the preceding variables" means: if `Y` and `Y'`
  agree in the preceding variables, the two rows differ by the difference of their main terms.
* `wittChange_scalar`, `fibre_points_witt`: the fibres over a fixed scalar input in the new coordinates, on points over `Ω`.

Difference: equivalent form, for the words "modulo polynomials". That `[M]` is bijective is proved on the points over
`Ω`; the finiteness and the polynomial isomorphism of `FiniteMap` are stated before the change. No external input.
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

/-- `f.B s` is the entrywise power `M^{(ℓ^s)}` of the matrix `M = f.B 0`. -/
def Frame.Powers {w : Setup C q} (f : Frame d w) : Prop := ∀ n i v, f.B n i v = f.B 0 i v ^ l ^ n

/-- The Moore matrix: there are `η_ν ∈ C` such that the frame is given by `M_{ν i} = η_ν^{ℓ^i}` and its powers. -/
theorem moore_frame [CharP C l] [IsAlgClosed C] (d : Pair l j T J) (w : Setup C q) :
    ∃ f : Frame d w, Frame.Powers f ∧ ∃ η : V d → C, ∀ i k, f.B 0 i k = w.world.c (η i ^ l ^ k.val) := by
  obtain ⟨η, _, inv, tw⟩ := II164.moore (l := l) d.P d.p d.p0 d.unit (redCoeffs l j C)
  let h (n : ℕ) := w.world.c.comp (iterateFrobenius C l n)
  let B (n : ℕ) := Matrix.of fun i k : Fin d.P.natDegree => h n (η i ^ (l ^ k.val))
  have unit (n) : IsUnit (B n).det := (Matrix.isUnit_iff_isUnit_det _).mp (inv.map (h n).mapMatrix)
  have hB (n : ℕ) (i k : V d) : B n i k = w.world.c (η i ^ l ^ k.val) ^ l ^ n := by
    simp only [B, h, Matrix.of_apply, RingHom.comp_apply, iterateFrobenius_def, map_pow]
    rw [← pow_mul, ← pow_mul, mul_comm]
  refine ⟨⟨B, fun n => (B n)⁻¹, fun n => Matrix.mul_nonsing_inv _ (unit n), fun n => Matrix.nonsing_inv_mul _ (unit n),
    fun n i k => w.world.fix _, ?_⟩, ?_, η, ?_⟩
  · intro n i v
    have E := congrArg (h n) (tw i v)
    simp only [map_sum, map_mul, map_pow] at E
    have H (k) : II168.mat d w k v ^ (l ^ n) = h n (redCoeffs l j C (mulX d.P k v)) := by
      unfold h II168.mat U
      simp only [RingHom.comp_apply, Matrix.of_apply, iterateFrobenius_def, map_pow]
    simp only [H, B, Matrix.of_apply, map_pow]
    exact E
  · intro n i v
    change B n i v = B 0 i v ^ l ^ n
    rw [hB, hB, pow_zero, pow_one]
  · intro i k
    change B 0 i k = _
    rw [hB, pow_zero, pow_one]

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par) {w : Setup C q} (f : Frame d w)

/-- The coordinates of `[M] · x`: the Witt matrix with entries `[M_{ν v}]` acts on the `V`-factor of each column. -/
def wittChange (x : Key g → O C) (k : Key g) : O C :=
  (∑ v, WittVector.teichmuller l (f.B 0 (idx g a gp k) v) *
    vec g.columns x (shift g a gp (col g.columns k) v)).coeff (lev g.columns k)

/-- The entry at level `s` is the one of `M^{(ℓ^s)}` plus a polynomial in the lower levels. -/
theorem wittChange_eq (pw : Frame.Powers f) (x : Key g → O C) (k : Key g) :
    wittChange g a gp f x k = mix g a gp f x k +
      (∑ v, WittVector.teichmuller l (f.B 0 (idx g a gp k) v) *
        II121.low (lev g.columns k) (vec g.columns x (shift g a gp (col g.columns k) v))).coeff (lev g.columns k) := by
  rw [wittChange, II121.row]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have e := vec_at g x (move g a gp k v)
  rw [col_move, lev_move] at e
  rw [WittVector.ghostComponent_teichmuller, e, pw (lev g.columns k)]

omit [CharZero K] [Algebra (ZMod l) C] in
/-- Equality of the variables of lower level in the columns of the same `V`-factor. -/
theorem low_congr (x y : Key g → O C) (i : Fin g.columns.count) (n : ℕ)
    (h : ∀ b, col g.columns b = i → lev g.columns b < n → x b = y b) :
    II121.low n (vec g.columns x i) = II121.low n (vec g.columns y i) := by
  ext e
  simp only [II121.low, WittVector.coeff_mk]
  split
  · next he =>
    simp only [vec, WittVector.coeff_mk]
    split
    · refine h _ ?_ ?_
      · rw [II169.col, Equiv.apply_symm_apply]
      · rw [lev, Equiv.apply_symm_apply]
        exact he
    · rfl
  · rfl

/-- Two values of `[M] x` at a coordinate, when the variables of lower level agree. -/
theorem wittChange_sub (pw : Frame.Powers f) (x y : Key g → O C) (k : Key g)
    (h : ∀ b v, col g.columns b = shift g a gp (col g.columns k) v → lev g.columns b < lev g.columns k → x b = y b) :
    wittChange g a gp f x k - wittChange g a gp f y k = mix g a gp f x k - mix g a gp f y k := by
  rw [wittChange_eq g a gp f pw, wittChange_eq g a gp f pw]
  simp only [fun v => low_congr g x y (shift g a gp (col g.columns k) v) (lev g.columns k) fun b => h b v]
  ring

/-- If `[M] x` and `[M] y` agree in a set of variables that contains, with each variable, those of the same order and of
lower or equal level, then `x` and `y` agree there. -/
theorem agree_of_wittChange (pw : Frame.Powers f) (x y : Key g → O C) (P : Key g → Prop)
    (closed : ∀ i b, P i → g.columns.order (col g.columns b) = g.columns.order (col g.columns i) →
      lev g.columns b ≤ lev g.columns i → P b)
    (h : ∀ i, P i → wittChange g a gp f x i = wittChange g a gp f y i) (i : Key g) (hi : P i) : x i = y i := by
  have H : ∀ n, ∀ i, lev g.columns i = n → P i → x i = y i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hn hi
      have same (v : V d) : mix g a gp f x (move g a gp i v) = mix g a gp f y (move g a gp i v) := by
        have D := wittChange_sub g a gp f pw x y (move g a gp i v) fun b u hb hl => by
          rw [lev_move] at hl
          refine ih _ (hl.trans_eq hn) b rfl (closed i b hi ?_ hl.le)
          rw [hb, ← col_move, order_move, order_move]
        rw [h _ (closed i _ hi (order_move g a gp i v) (lev_move g a gp i v).le), sub_self] at D
        exact (sub_eq_zero.mp D.symm)
      have e (z : Key g → O C) : z i = ∑ v, f.D (lev g.columns i) (idx g a gp i) v * mix g a gp f z (move g a gp i v) :=
        (congrFun (inverse g a gp f.D f.B f.rev z) i).symm
      rw [e x, e y]
      exact sum_congr rfl fun v _ => by rw [same v]
  exact H _ i rfl hi

/-- `[M]` is a change of coordinates. -/
theorem wittChange_bijective (pw : Frame.Powers f) : Function.Bijective (wittChange g a gp f) := by
  refine ⟨fun x y h => funext fun i => agree_of_wittChange g a gp f pw x y (fun _ => True) (fun _ _ _ _ _ => trivial)
    (fun i _ => congrFun h i) i trivial, fun y => ?_⟩
  have H (b : ℕ) : ∃ x : Key g → O C, ∀ k, lev g.columns k < b → wittChange g a gp f x k = y k := by
    induction b with
    | zero => exact ⟨0, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ b ih =>
      obtain ⟨x, hx⟩ := ih
      let z : Key g → O C := changeV g a gp f.D fun k => y k - wittChange g a gp f x k + mix g a gp f x k
      let x' : Key g → O C := fun k => if lev g.columns k = b then z k else x k
      have old (i : Key g) (hi : lev g.columns i < b) : x' i = x i := ite_eq_right hi.ne
      have hz : mix g a gp f z = fun k => y k - wittChange g a gp f x k + mix g a gp f x k :=
        inverse g a gp f.B f.D f.inv _
      refine ⟨x', fun k hk => ?_⟩
      have D := wittChange_sub g a gp f pw x' x k fun i _ _ hi => old i (hi.trans_le (Nat.lt_succ_iff.mp hk))
      rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with hb | hb
      · have e : mix g a gp f x' k = mix g a gp f x k := by
          unfold II169.mix changeV
          exact sum_congr rfl fun v _ => congrArg _ (old _ ((lev_move g a gp k v).trans_lt hb))
        rw [e, sub_self] at D
        exact (sub_eq_zero.mp D).trans (hx k hb)
      · have e : mix g a gp f x' k = mix g a gp f z k := by
          unfold II169.mix changeV
          exact sum_congr rfl fun v _ => congrArg _
            (show x' (move g a gp k v) = z (move g a gp k v) from ite_eq_left ((lev_move g a gp k v).trans hb))
        rw [e, hz] at D
        linear_combination D
  obtain ⟨x, hx⟩ := H (univ.sup (fun k : Key g => lev g.columns k) + 1)
  exact ⟨x, funext fun k => hx k (Nat.lt_succ_of_le (le_sup (f := fun k : Key g => lev g.columns k) (mem_univ k)))⟩

/-- The scalar coordinates of `[M] x` and `[M] y` agree exactly when those of `x` and `y` agree. -/
theorem wittChange_scalar (pw : Frame.Powers f) (x y : Key g → O C) :
    (∀ k, g.columns.order (col g.columns k) = 0 → wittChange g a gp f x k = wittChange g a gp f y k) ↔
      ∀ k, g.columns.order (col g.columns k) = 0 → x k = y k := by
  refine ⟨agree_of_wittChange g a gp f pw x y (fun k => g.columns.order (col g.columns k) = 0)
    fun i b hi ho _ => ho.trans hi, fun h k hk => sub_eq_zero.mp ?_⟩
  have e : mix g a gp f x k = mix g a gp f y k := by
    unfold II169.mix changeV
    exact sum_congr rfl fun v _ => congrArg _ (h _ ((order_move g a gp k v).trans hk))
  rw [wittChange_sub g a gp f pw x y k fun b v hb _ => h b (by rw [hb, ← col_move, order_move, hk]), e, sub_self]

/-- Unique points in the fibres over a fixed scalar input, in the new coordinates. -/
theorem fibre_points_change (pw : Frame.Powers f) (F : (Key g → O C) → Key g → O C) (x₀ y : Key g → O C)
    (H : ∀ y', (∀ k, g.columns.order (col g.columns k) = 0 → y' k = F x₀ k) →
      ∃! x : Key g → O C, (∀ k, g.columns.order (col g.columns k) = 0 → x k = x₀ k) ∧ F x = y')
    (hy : ∀ k, g.columns.order (col g.columns k) = 0 → y k = wittChange g a gp f (F x₀) k) :
    ∃! x : Key g → O C, (∀ k, g.columns.order (col g.columns k) = 0 →
      wittChange g a gp f x k = wittChange g a gp f x₀ k) ∧ wittChange g a gp f (F x) = y := by
  obtain ⟨y', rfl⟩ := (wittChange_bijective g a gp f pw).2 y
  obtain ⟨x, ⟨h1, h2⟩, h3⟩ := H y' ((wittChange_scalar g a gp f pw _ _).mp hy)
  exact ⟨x, ⟨(wittChange_scalar g a gp f pw _ _).mpr h1, congrArg _ h2⟩, fun z hz =>
    h3 z ⟨(wittChange_scalar g a gp f pw _ _).mp hz.1, (wittChange_bijective g a gp f pw).1 hz.2⟩⟩

variable (r : LocalRows C g.columns.dim) (rep : Represents g a gp r) [CharP C l]

include rep in
/-- A row of `L` takes the same value at two points that agree up to its level. -/
theorem linear_congr (k : Key g) (x y : Key g → O C)
    (h : ∀ i, lev g.columns i ≤ lev g.columns k →
      (g.columns.order (col g.columns k) = 0 → g.columns.order (col g.columns i) = 0) → x i = y i) :
    linearMap g r w x k = linearMap g r w y k := by
  have D := linear_difference g a gp r rep w k x y fun i hi hs => h i (by
    rcases hi with hi | hi
    · exact hi.le
    · exact hi.1.le) hs
  rw [act_congr g a gp r rep w k x y h, sub_self] at D
  exact sub_eq_zero.mp D

variable [CharP (O C) l]

include rep in
/-- The rows in the new coordinates, for both maps and all orders. -/
theorem main_row_witt (pw : Frame.Powers f) (k : Key g) (x y : Key g → O C)
    (h : AgreeBefore g k (wittChange g a gp f x) (wittChange g a gp f y)) :
    wittChange g a gp f (act (II155.i C) r x) k - wittChange g a gp f (act (II155.i C) r y) k =
        mainTerms g a gp (wittChange g a gp f x) k - mainTerms g a gp (wittChange g a gp f y) k ∧
      wittChange g a gp f (linearMap g r w x) k - wittChange g a gp f (linearMap g r w y) k =
        mainTerms g a gp (wittChange g a gp f x) k - mainTerms g a gp (wittChange g a gp f y) k := by
  have ag : AgreeBefore g k x y := fun i hi hs => agree_of_wittChange g a gp f pw x y
    (fun i => Early g.columns (col g.columns k) (lev g.columns k) i ∧
      (g.columns.order (col g.columns k) = 0 → g.columns.order (col g.columns i) = 0))
    (fun i b hi ho hl => ⟨by
      rcases hi.1 with h1 | h1
      · exact Or.inl (hl.trans_lt h1)
      · rcases (hl.trans_eq h1.1).lt_or_eq with h2 | h2
        · exact Or.inl h2
        · exact Or.inr ⟨h2, ho.trans_lt h1.2⟩, fun h0 => ho.trans (hi.2 h0)⟩)
    (fun i hi => h i hi.1 hi.2) i ⟨hi, hs⟩
  -- lower levels in the columns of the same order as `k`
  have lower (b : Key g) (k' : Key g) (v : V d)
      (ho : g.columns.order (col g.columns k') = g.columns.order (col g.columns k))
      (hl' : lev g.columns k' = lev g.columns k)
      (hb : col g.columns b = shift g a gp (col g.columns k') v) (hl : lev g.columns b < lev g.columns k') :
      g.columns.order (col g.columns b) = g.columns.order (col g.columns k) ∧ lev g.columns b < lev g.columns k := by
    refine ⟨?_, hl.trans_eq hl'⟩
    rw [hb, ← col_move, order_move, ho]
  have same (k' : Key g) (ho : g.columns.order (col g.columns k') = g.columns.order (col g.columns k))
      (hl' : lev g.columns k' = lev g.columns k) :
      wittChange g a gp f x k' - wittChange g a gp f y k' = mix g a gp f x k' - mix g a gp f y k' :=
    wittChange_sub g a gp f pw x y k' fun b v hb hl =>
      have e := lower b k' v ho hl' hb hl
      ag b (Or.inl e.2) fun h0 => e.1.trans h0
  have sP : wittChange g a gp f (act (II155.i C) r x) k - wittChange g a gp f (act (II155.i C) r y) k =
      mix g a gp f (act (II155.i C) r x) k - mix g a gp f (act (II155.i C) r y) k :=
    wittChange_sub g a gp f pw _ _ k fun b v hb hl => act_congr g a gp r rep w b x y fun i hi hs =>
      have e := lower b k v rfl rfl hb hl
      ag i (Or.inl (hi.trans_lt e.2)) fun h0 => hs (e.1.trans h0)
  have sL : wittChange g a gp f (linearMap g r w x) k - wittChange g a gp f (linearMap g r w y) k =
      mix g a gp f (linearMap g r w x) k - mix g a gp f (linearMap g r w y) k :=
    wittChange_sub g a gp f pw _ _ k fun b v hb hl => linear_congr g a gp r rep b x y fun i hi hs =>
      have e := lower b k v rfl rfl hb hl
      ag i (Or.inl (hi.trans_lt e.2)) fun h0 => hs (e.1.trans h0)
  have main : mainTerms g a gp (mix g a gp f x) k - mainTerms g a gp (mix g a gp f y) k =
      mainTerms g a gp (wittChange g a gp f x) k - mainTerms g a gp (wittChange g a gp f y) k := by
    have h1 := same k rfl rfl
    have h2 : previousValue g a gp (wittChange g a gp f x) k - previousValue g a gp (wittChange g a gp f y) k =
        previousValue g a gp (mix g a gp f x) k - previousValue g a gp (mix g a gp f y) k := by
      by_cases hp0 : 0 < (II159.pos g a gp (col g.columns k)).2.val
      · simp only [previousValue, dite_eq_left hp0]
        exact same _ (order_previous g a gp k hp0) (lev_previous g a gp k hp0)
      · simp only [previousValue, dite_eq_right hp0]
    have h3 : wittChange g a gp f x k ^ l - wittChange g a gp f y k ^ l = mix g a gp f x k ^ l - mix g a gp f y k ^ l := by
      rw [← sub_pow_char, ← sub_pow_char, h1]
    unfold mainTerms
    split
    · linear_combination
        (-((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.A k) ^ l ^ lev g.columns k) * h1 -
          ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k * h2 -
          siteValue g C t.B k ^ l ^ lev g.columns k * h3
    · linear_combination
        (-((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.A k) ^ l ^ lev g.columns k) * h1 -
          ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k * h2
  have H := main_row g a gp r rep w f k x y ag
  exact ⟨sP.trans (H.1.trans main), sL.trans (H.2.trans main)⟩

include rep in
/-- **Lemma 3.4, scalar rows**, in the coordinates of the article. Let `j = 0` at `k`. If `[M] x` and `[M] y` agree in the
scalar variables of lower level, the rows of `L` (and of `Φ`) at the two points differ by the difference of
`a^{ℓ^s} Y_{ν,l,s} + b^{ℓ^s} Y_{ν,l,s}^ℓ + d_0^{ℓ^s} Y_{ν,l-1,s}`. So a scalar row involves only scalar inputs. -/
theorem scalar_row_witt (pw : Frame.Powers f) (k : Key g) (hk : g.columns.order (col g.columns k) = 0)
    (x y : Key g → O C)
    (h : ∀ i, lev g.columns i < lev g.columns k → g.columns.order (col g.columns i) = 0 →
      wittChange g a gp f x i = wittChange g a gp f y i) :
    let row (Y : Key g → O C) := siteValue g C t.A k ^ l ^ lev g.columns k * Y k +
      siteValue g C t.B k ^ l ^ lev g.columns k * Y k ^ l +
      siteValue g C t.D k ^ l ^ lev g.columns k * previousValue g a gp Y k
    wittChange g a gp f (linearMap g r w x) k - wittChange g a gp f (linearMap g r w y) k =
        row (wittChange g a gp f x) - row (wittChange g a gp f y) ∧
      wittChange g a gp f (act (II155.i C) r x) k - wittChange g a gp f (act (II155.i C) r y) k =
        row (wittChange g a gp f x) - row (wittChange g a gp f y) := by
  intro row
  have ag : AgreeBefore g k (wittChange g a gp f x) (wittChange g a gp f y) := by
    intro i hi hs
    rcases hi with hi | hi
    · exact h i hi (hs hk)
    · exact absurd hi.2 (by rw [hk]; exact Nat.not_lt_zero _)
  have e (z : Key g → O C) : mainTerms g a gp z k = row z := by
    simp only [mainTerms, row, hk, pow_zero, one_mul, ite_true]
    ring
  have H := main_row_witt g a gp f r rep pw k x y ag
  rw [e, e] at H
  exact ⟨H.2, H.1⟩

include rep in
/-- **Lemma 3.4, rows of positive order**, in the coordinates of the article. Let `j > 0` at `k`. If `[M] x` and `[M] y`
agree in the variables of lower level and in those of the same level and lower order, the rows at the two points differ
by the difference of `(q^j a)^{ℓ^s} Y_{ν,l,s} + (q^j d_0)^{ℓ^s} Y_{ν,l-1,s}`. So the current variable occurs only
linearly, with coefficient `(q^j a)^{ℓ^s}`, and all the other inputs precede it. -/
theorem positive_row_witt (pw : Frame.Powers f) (k : Key g) (hk : 0 < g.columns.order (col g.columns k))
    (x y : Key g → O C)
    (h : ∀ i, Early g.columns (col g.columns k) (lev g.columns k) i →
      wittChange g a gp f x i = wittChange g a gp f y i) :
    let row (Y : Key g → O C) :=
      ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.A k) ^ l ^ lev g.columns k * Y k +
      ((q : O C) ^ g.columns.order (col g.columns k) * siteValue g C t.D k) ^ l ^ lev g.columns k *
        previousValue g a gp Y k
    wittChange g a gp f (linearMap g r w x) k - wittChange g a gp f (linearMap g r w y) k =
        row (wittChange g a gp f x) - row (wittChange g a gp f y) ∧
      wittChange g a gp f (act (II155.i C) r x) k - wittChange g a gp f (act (II155.i C) r y) k =
        row (wittChange g a gp f x) - row (wittChange g a gp f y) := by
  intro row
  have e (z : Key g → O C) : mainTerms g a gp z k = row z := by
    simp only [mainTerms, row, ite_eq_right hk.ne', add_zero]
  have H := main_row_witt g a gp f r rep pw k x y fun i hi _ => h i hi
  rw [e, e] at H
  exact ⟨H.2, H.1⟩

omit [CharP (O C) l] in
include rep in
/-- **Lemma 3.4, fibres on points over `Ω`**, in the coordinates of the article. Fix a scalar input, the scalar
coordinates of `[M] x₀`. For every `y` in the fibre over the resulting scalar output there is exactly one point with
this scalar input whose image has coordinates `y`; for `Φ` and for `L`. -/
theorem fibre_points_witt (pw : Frame.Powers f) (cop : Nat.Coprime q l) (hab : Joint.Long.NonzeroWeights C t)
    (x₀ y : Key g → O C) :
    ((∀ k, g.columns.order (col g.columns k) = 0 → y k = wittChange g a gp f (act (II155.i C) r x₀) k) →
      ∃! x : Key g → O C, (∀ k, g.columns.order (col g.columns k) = 0 →
        wittChange g a gp f x k = wittChange g a gp f x₀ k) ∧ wittChange g a gp f (act (II155.i C) r x) = y) ∧
    ((∀ k, g.columns.order (col g.columns k) = 0 → y k = wittChange g a gp f (linearMap g r w x₀) k) →
      ∃! x : Key g → O C, (∀ k, g.columns.order (col g.columns k) = 0 →
        wittChange g a gp f x k = wittChange g a gp f x₀ k) ∧ wittChange g a gp f (linearMap g r w x) = y) :=
  ⟨fibre_points_change g a gp f pw _ x₀ y fun y' => (fibre_points g a gp r rep w cop hab x₀ y').1,
    fibre_points_change g a gp f pw _ x₀ y fun y' => (fibre_points g a gp r rep w cop hab x₀ y').2⟩

end CandidateII.Local
