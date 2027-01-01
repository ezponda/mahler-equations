import Core.Mask161
import Core.Weights161
import Core.Finite161
import Core.Top161
import Core.RatJump161
noncomputable section
namespace II161
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154 II159
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J}
variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
  (i : Fin g.columns.count) (n : ℕ)

variable (C : Type) [Field C] [Algebra (ZMod l) C] [CharP C l]
theorem sibW (b : Rect d.P d.Q) :
    g.columns.wpos (sibling g a gp i b) = b.2.val :=
  congrArg (fun z : Rect d.P d.Q => z.2.val) (sib_fields g a gp i b).2.2.2.2

theorem shortSum :
    (∑ b, term g a gp i n C (top (short t _) b)) =
    MvPolynomial.C ((wt C (g.columns.site i) (t.A (g.columns.block i).1) *
      (q : RatFunc C)^g.columns.order i)^(l^n)) * cell g.columns i n C := by
  let z := II159.pos g a gp i
  have E (b : Rect d.P d.Q) : term g a gp i n C (top (short t _) b) =
      MvPolynomial.C (atSite C l j (g.columns.site i)
        (factor t d (g.columns.block i).1 (g.columns.order i) z (top (short t _) b))) ^ (l^n) *
      (cell g.columns (sibling g a gp i b) n C -
        (vec g.columns (keep g.columns i n C) (sibling g a gp i b)).coeff n) := by
    have H := (wired g a gp i (top (short t _) b) (Or.inl rfl)).2.2 rfl
    simp only [term,H]
    simp only [circuit,short,top,hp.out.ne_one.symm,ite_false,true_or,ite_true]
    rfl
  rw [sum_eq_single z]
  · rw [E,shortTop C _ _ _ _ _ le_rfl,ite_eq_left rfl,
      show sibling g a gp i z = i from sib_self g a gp i,dropped C i i n rfl le_rfl,sub_zero,map_pow]
  · intro b _ ne
    rw [E]
    by_cases h : z.2.val ≤ b.2.val
    · rw [shortTop C _ _ _ _ _ h,ite_eq_right ne.symm,map_zero,zero_pow (pow_pos hp.out.pos n).ne',zero_mul]
    have w : g.columns.wpos (sibling g a gp i b) < g.columns.wpos i := by
      rw [sibW]
      exact lt_of_not_ge h
    rw [kept C i _ n n (Or.inr ⟨rfl,Or.inr ⟨(sib_fields g a gp i b).2.2.1,w⟩⟩),sub_self,mul_zero]
  · simp

def vmat (d : Pair l j T J) (z : RatFunc C) (n : ℕ) (u v : Fin d.P.natDegree) :=
  (RatFunc.C (redCoeffs l j C (mulX d.P u v)) * z)^(l^n)

theorem farSum :
    (∑ b, term g a gp i n C (top (far t _) b)) =
    if g.columns.order i = 0 then
    ∑ v, MvPolynomial.C (vmat C d (wt C (g.columns.site i) (t.B (g.columns.block i).1))
      n (II159.pos g a gp i).1 v) *
      cell g.columns (sibling g a gp i (v,(II159.pos g a gp i).2)) n C ^ l
    else 0 := by
  let z := II159.pos g a gp i
  have E (b : Rect d.P d.Q) : term g a gp i n C (top (far t _) b) =
      MvPolynomial.C (atSite C l j (g.columns.site i)
        (factor t d (g.columns.block i).1 (g.columns.order i) z (top (far t _) b))) ^ (l^n) *
      (cell g.columns (sibling g a gp i b) n C ^l -
        (vec g.columns (keep g.columns i n C) (sibling g a gp i b)).coeff n ^l) := by
    have H := (wired g a gp i (top (far t _) b) (Or.inr rfl)).2.2 rfl
    simp only [term,H]
    simp only [circuit,far,top,or_true,ite_true]
    rfl
  by_cases h : g.columns.order i = 0
  · rw [ite_eq_left h,Fintype.sum_prod_type]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single z.2]
    · have w : g.columns.wpos i ≤ g.columns.wpos (sibling g a gp i (v,z.2)) := by
        rw [sibW]; exact le_rfl
      rw [E,farTop,dropped C i _ n (sib_fields g a gp i _).2.2.1 w,
        ite_eq_left (And.intro rfl h),zero_pow hp.out.ne_zero,sub_zero,← map_pow]
      rfl
    · intro w _ hw
      rw [E,farTop,ite_eq_right (fun k => hw k.1.symm),map_zero,zero_pow (pow_pos hp.out.pos n).ne',zero_mul]
    · simp
  rw [ite_eq_right h]
  apply sum_eq_zero
  intro b _
  rw [E,farTop,ite_eq_right (fun k => h k.2),map_zero,zero_pow (pow_pos hp.out.pos n).ne',zero_mul]
