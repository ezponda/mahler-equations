import CandidateII.Joint.LongGeneric

/-!
# Triangular form of a Witt level, for the map of the article (Article II, Lemma 3.4, `norm:diag`, first part)

Printed statement: order the variables by Witt level `s`, then by `j`, then by chain `(c,g,m,ν)` and increasing
position `l`. Modulo polynomials in lower levels, a scalar row of `L` is
`a^{ℓ^s} Y_{ν,l,s} + b^{ℓ^s} Y_{ν,l,s}^ℓ + d_0^{ℓ^s} Y_{ν,l-1,s}`. At `j > 0` the current variable occurs only linearly,
with coefficient `(q^j a)^{ℓ^s}`. All other inputs precede it. Scalar rows involve only scalar inputs.

The theorems are for the actual reduced system of a finite list of blocks, orders and derivatives (`r`, with
`Represents g a gp r`, as in Lemma 3.10): `act (II155.i C) r` is `Φ` and `linearMap g r w` is `L`, on the points
over `Ω`; the coefficients belong to `k = C(x)`. A key `k` is a coordinate; `lev` is its Witt level `s`, `order (col k)`
its argument order `j`, `idx` its index on the `V`-factor and `wpos (col k)` its position `l`. `mix` is the change of
coordinates by the Moore matrix on the `V`-factor, applied to the coordinates of level `s` with `M^{(ℓ^s)}`.

* `main_row`: the form of a row of `Φ` and of `L`. If `x` and `y` agree in the variables of lower level, and of the
  same level and lower order `j`, then the difference of the rows at `x` and `y` is the difference of the main terms.
  In a scalar row (`j = 0`) only scalar variables are compared, so a scalar row involves only scalar inputs.
* `scalar_row` (`j = 0`) and `positive_row` (`j > 0`).

Difference: equivalent form. "Modulo polynomials in the preceding variables" is stated as: the row minus its main
terms takes the same value at two points that agree in the preceding variables. The print applies the Witt vector
`[M]` to a whole Witt column; here the coordinates of level `s` are changed by `M^{(ℓ^s)}`, which differs from it by
polynomials in lower levels.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II108 II150 II151 II153 II154 II155 II156 II157 II119 II159 II161 II162 II164 II166 II168 II169
open Finset MvPolynomial
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]

section Early
omit [CharZero K]

/-- The variables that precede the column `i` at level `n`: lower level, or the same level and lower order. -/
def Early (s : Columns l j G) (i : Fin s.count) (n : ℕ) (k : Fin s.dim) : Prop :=
  (s.index k).2.val < n ∨ (s.index k).2.val = n ∧ s.order (s.index k).1 < s.order i

/-- Keep the preceding variables and put zero for the others. -/
def earlyPart {A : Type} [Zero A] (s : Columns l j G) (i : Fin s.count) (n : ℕ) (x : Fin s.dim → A)
    (k : Fin s.dim) : A := if Early s i n k then x k else 0

theorem early_coeff {A : Type} [CommRing A] (s : Columns l j G) (i b : Fin s.count) (n e : ℕ) (x : Fin s.dim → A) :
    (vec s (earlyPart s i n x) b).coeff e =
      if e < n ∨ e = n ∧ s.order b < s.order i then (vec s x b).coeff e else 0 := by
  simp only [vec, WittVector.coeff_mk]
  by_cases h : e < s.len b
  · have E : Early s i n (s.index.symm ⟨b, ⟨e, h⟩⟩) ↔ e < n ∨ e = n ∧ s.order b < s.order i := by
      unfold Early
      rw [Equiv.apply_symm_apply]
    simp only [dite_eq_left h, earlyPart, E]
  · simp only [dite_eq_right h, ite_self]

omit [Algebra (ZMod l) C] in
theorem eval_early (s : Columns l j G) (i : Fin s.count) (n : ℕ) (x : Fin s.dim → O C) (P : Poly C s) :
    eval₂Hom (II155.i C) x (aeval (R := RatFunc C) (earlyPart s i n (Xs s C)) P) =
      eval₂Hom (II155.i C) (earlyPart s i n x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k ih =>
    rw [map_mul, map_mul, ih, map_mul, aeval_X]
    by_cases h : Early s i n k <;> simp [earlyPart, h, Xs]

end Early

section Rows
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)

/-- The column one position before in the same chain. -/
def down (i : Fin g.columns.count) (_h : 0 < (II159.pos g a gp i).2.val) : Fin g.columns.count :=
  sibling g a gp i ((II159.pos g a gp i).1,
    ⟨(II159.pos g a gp i).2.val - 1, (Nat.sub_le _ _).trans_lt (II159.pos g a gp i).2.isLt⟩)

/-- The value of the short weight between two positions at level zero. -/
theorem short_entry [CharP C l] (c : I) (e k : ℕ) (x y : Rect d.P d.Q) :
    atSite C l j e (factor t d c k x (top (short t c) y)) =
      if x = y then wt C e (t.A c) * (q : RatFunc C) ^ k
      else if x.1 = y.1 ∧ y.2.val + 1 = x.2.val then wt C e (t.D c) * (q : RatFunc C) ^ k else 0 := by
  have hq : ((Polynomial.C ((q * (short t c).val : ℕ) : base l j) ^ k).map (redCoeffs l j C)).eval₂ RatFunc.C
      (RatFunc.X ^ e) = (q : RatFunc C) ^ k := by
    rw [Polynomial.map_pow, Polynomial.map_C, Polynomial.eval₂_pow, Polynomial.eval₂_C, map_natCast, map_natCast,
      show q * (short t c).val = q from mul_one q]
  rw [factorTop, atSite, Polynomial.map_mul, Polynomial.eval₂_mul, hq, one C j t c d.P d.Q _ rfl, nilShift C (d := d)]
  by_cases h : x = y
  · subst h
    simp [wt]
  · by_cases h1 : x.1 = y.1 <;> by_cases h2 : y.2.val + 1 = x.2.val <;> simp [h, h1, h2, wt]

variable (i : Fin g.columns.count) (n : ℕ)

/-- The summand of one input in the difference between a row and its value at the preceding variables. -/
def jumpTerm (C : Type) [Field C] [Algebra (ZMod l) C] (e : Inputs d g i) : Poly C g.columns :=
  if e.1.val = 1 ∨ e.1.val = l then
    MvPolynomial.C (atSite C l j (g.columns.site i) ((circuit g a gp i).pol e)) ^ (l ^ n) *
      (if e.1.val = l then (vec g.columns (Xs g.columns C) (wire g a gp i e)).coeff n ^ l -
          (vec g.columns (earlyPart g.columns i n (Xs g.columns C)) (wire g a gp i e)).coeff n ^ l
        else (vec g.columns (Xs g.columns C) (wire g a gp i e)).coeff n -
          (vec g.columns (earlyPart g.columns i n (Xs g.columns C)) (wire g a gp i e)).coeff n)
  else 0

theorem jump_support (e : Inputs d g i) (h : jumpTerm g a gp i n C e ≠ 0) :
    (e.1.val = 1 ∨ e.1.val = l) ∧ e.2.2.2.val = g.columns.order i := by
  by_cases p : e.1.val = 1 ∨ e.1.val = l
  · refine ⟨p, ?_⟩
    by_contra hn
    apply h
    have r := (wired g a gp i e p).2.1
    have o : g.columns.order (wire g a gp i e) < g.columns.order i :=
      r.trans_lt (lt_of_le_of_ne (earlier e) hn)
    rw [jumpTerm, ite_eq_left p, early_coeff, ite_eq_left (Or.inr ⟨rfl, o⟩), sub_self, sub_self, ite_self, mul_zero]
  · exact absurd (by rw [jumpTerm, ite_eq_right p]) h

theorem jump_top (e : ↥(alphabet t (g.columns.block i).1)) (he : e.val = 1 ∨ e.val = l) (b : Rect d.P d.Q) :
    jumpTerm g a gp i n C (top e b) =
      MvPolynomial.C (atSite C l j (g.columns.site i)
        (factor t d (g.columns.block i).1 (g.columns.order i) (II159.pos g a gp i) (top e b))) ^ (l ^ n) *
        (if e.val = l then cell g.columns (sibling g a gp i b) n C ^ l else cell g.columns (sibling g a gp i b) n C) := by
  have H := (wired g a gp i (top e b) he).2.2 rfl
  have o := (sib_fields g a gp i b).2.2.1
  have z : (vec g.columns (earlyPart g.columns i n (Xs g.columns C)) (wire g a gp i (top e b))).coeff n = 0 := by
    rw [early_coeff, H, ite_eq_right]
    rintro (h | ⟨-, h⟩)
    · exact lt_irrefl _ h
    · exact (o ▸ h).ne rfl
  rw [jumpTerm, z, H, zero_pow hp.out.ne_zero, sub_zero, sub_zero]
  exact ite_eq_left he

variable [CharP C l]

/-- A row minus its value at the preceding variables, as a polynomial. -/
theorem jump (r : LocalRows C g.columns.dim) (rep : Represents g a gp r) (hn : n < g.columns.len i) :
    let k := g.columns.index.symm ⟨i, ⟨n, hn⟩⟩
    r.coords k - aeval (R := RatFunc C) (earlyPart g.columns i n (Xs g.columns C)) (r.coords k) =
      MvPolynomial.C ((wt C (g.columns.site i) (t.A (g.columns.block i).1) *
          (q : RatFunc C) ^ g.columns.order i) ^ (l ^ n)) * cell g.columns i n C +
        (if h : 0 < (II159.pos g a gp i).2.val then
          MvPolynomial.C ((wt C (g.columns.site i) (t.D (g.columns.block i).1) *
            (q : RatFunc C) ^ g.columns.order i) ^ (l ^ n)) * cell g.columns (down g a gp i h) n C else 0) +
        (if g.columns.order i = 0 then
          ∑ v, MvPolynomial.C (vmat C d (wt C (g.columns.site i) (t.B (g.columns.block i).1)) n
            (II159.pos g a gp i).1 v) * cell g.columns (sibling g a gp i (v, (II159.pos g a gp i).2)) n C ^ l
          else 0) := by
  intro k
  have pn : l ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have he := rep k
  unfold k at he
  rw [Equiv.apply_symm_apply] at he
  have E := ratJump (circuit g a gp i) n (r.d k) (r.p k) (r.good k) he (Xs g.columns C)
    (earlyPart g.columns i n (Xs g.columns C)) (fun b e h => by rw [early_coeff, ite_eq_left (Or.inl h)])
  have ex : aeval (R := RatFunc C) (Xs g.columns C) (r.coords k) = r.coords k := by simp [Xs]
  have E' : r.coords k - aeval (R := RatFunc C) (earlyPart g.columns i n (Xs g.columns C)) (r.coords k) =
      ∑ e, jumpTerm g a gp i n C e := by
    conv_lhs => lhs; rw [← ex]
    exact E
  rw [E', sumTop _ (jump_support g a gp i n)]
  congr 1
  · have hs : ¬ (short t (g.columns.block i).1).val = l := hp.out.ne_one.symm
    set z := II159.pos g a gp i with hz
    have split (b : Rect d.P d.Q) (A D : RatFunc C) (c : Poly C g.columns) :
        MvPolynomial.C (if z = b then A else if z.1 = b.1 ∧ b.2.val + 1 = z.2.val then D else 0) ^ (l ^ n) * c =
          (if z = b then MvPolynomial.C (A ^ (l ^ n)) * c else 0) +
            if z.1 = b.1 ∧ b.2.val + 1 = z.2.val then MvPolynomial.C (D ^ (l ^ n)) * c else 0 := by
      by_cases h : z = b
      · subst h
        have h2 : ¬ (z.1 = z.1 ∧ z.2.val + 1 = z.2.val) := by omega
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h2, add_zero, map_pow]
      · rw [ite_eq_right h, ite_eq_right h, zero_add]
        by_cases h2 : z.1 = b.1 ∧ b.2.val + 1 = z.2.val
        · rw [ite_eq_left h2, ite_eq_left h2, map_pow]
        · rw [ite_eq_right h2, ite_eq_right h2, map_zero, zero_pow pn, zero_mul]
    have first (b : Rect d.P d.Q) : jumpTerm g a gp i n C (top (short t (g.columns.block i).1) b) =
        (if z = b then MvPolynomial.C ((wt C (g.columns.site i) (t.A (g.columns.block i).1) *
          (q : RatFunc C) ^ g.columns.order i) ^ (l ^ n)) * cell g.columns (sibling g a gp i b) n C else 0) +
        if z.1 = b.1 ∧ b.2.val + 1 = z.2.val then
          MvPolynomial.C ((wt C (g.columns.site i) (t.D (g.columns.block i).1) *
            (q : RatFunc C) ^ g.columns.order i) ^ (l ^ n)) * cell g.columns (sibling g a gp i b) n C else 0 := by
      have h1 := jump_top (C := C) g a gp i n (short t (g.columns.block i).1) (Or.inl rfl) b
      rw [ite_eq_right hs, short_entry] at h1
      exact h1.trans (split b _ _ _)
    rw [sum_congr rfl fun b _ => first b, sum_add_distrib]
    congr 1
    · rw [sum_ite_eq, ite_eq_left (mem_univ _), hz, sib_self]
    · by_cases h : 0 < z.2.val
      · rw [dite_eq_left h, sum_eq_single (z.1, ⟨z.2.val - 1, (Nat.sub_le _ _).trans_lt z.2.isLt⟩)]
        · rw [ite_eq_left ⟨rfl, Nat.sub_add_cancel h⟩]
          rfl
        · intro b _ hb
          rw [ite_eq_right]
          rintro ⟨h1, h2⟩
          exact hb (Prod.ext h1.symm (Fin.ext (show b.2.val = z.2.val - 1 by omega)))
        · exact fun h => absurd (mem_univ _) h
      · rw [dite_eq_right h]
        refine sum_eq_zero fun b _ => ite_eq_right ?_
        rintro ⟨-, h2⟩
        omega
  · have hf : (far t (g.columns.block i).1).val = l := rfl
    simp only [jump_top g a gp i n (far t _) (Or.inr rfl), ite_eq_left hf, farTop]
    by_cases h : g.columns.order i = 0
    · rw [ite_eq_left h, Fintype.sum_prod_type]
      refine sum_congr rfl fun v _ => ?_
      rw [sum_eq_single (II159.pos g a gp i).2]
      · rw [ite_eq_left ⟨rfl, h⟩, ← map_pow]
        rfl
      · intro b _ hb
        rw [ite_eq_right fun k => hb k.1.symm, map_zero, zero_pow pn, zero_mul]
      · exact fun h => absurd (mem_univ _) h
    · rw [ite_eq_right h]
      refine sum_eq_zero fun b _ => ?_
      rw [ite_eq_right fun k => h k.2, map_zero, zero_pow pn, zero_mul]

end Rows

end CandidateII.Local
