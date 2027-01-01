import Core.Group164
import Core.MooreApply164
noncomputable section
namespace II164
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

abbrev shift (i : Fin g.columns.count) (v : Fin d.P.natDegree) :=
  sibling g a gp i (v,(II159.pos g a gp i).2)

theorem shift_pos (i : Fin g.columns.count) (v : Fin d.P.natDegree) :
    II159.pos g a gp (shift g a gp i v) = (v,(II159.pos g a gp i).2) :=
  (sib_fields g a gp i _).2.2.2.2

theorem shift_shift (i : Fin g.columns.count) (v u : Fin d.P.natDegree) :
    shift g a gp (shift g a gp i v) u = shift g a gp i u := by
  unfold shift
  rw [(sib_fields g a gp i _).2.2.2.2,sib_sib]

theorem shift_same (i : Fin g.columns.count) :
    shift g a gp i (II159.pos g a gp i).1 = i := sib_self g a gp i

def height (s : Columns l j G) (i : Fin s.count) (n : ℕ) :=
  (univ.filter (lower s i n)).card

theorem shift_height (i : Fin g.columns.count) (v : Fin d.P.natDegree) (n : ℕ) :
    height g.columns (shift g a gp i v) n = height g.columns i n := by
  have H := sib_fields g a gp i (v,(II159.pos g a gp i).2)
  have W := congrArg (fun z => z.2.val) H.2.2.2.2
  change g.columns.wpos (shift g a gp i v) = g.columns.wpos i at W
  have O : g.columns.order (shift g a gp i v) = g.columns.order i := H.2.2.1
  unfold height
  congr 2
  funext k
  simp only [lower,W,O]

omit [CharZero K] in
theorem lower_height (s : Columns l j G) (i : Fin s.count) (n : ℕ) (k : Fin s.dim)
    (hk : lower s i n k) : height s (s.index k).1 (s.index k).2.val < height s i n := by
  apply card_lt_card
  constructor
  · intro b hb
    simp only [mem_filter,mem_univ,true_and,lower] at hb ⊢
    unfold lower at hk
    dsimp only at hk
    omega
  · intro he
    have H := he (mem_filter.mpr ⟨mem_univ k,hk⟩)
    simp [lower] at H

variable [CharP (O C) l] [IsAlgClosed C]
def diag (i : Fin g.columns.count) (n : ℕ) (x : Fin d.P.natDegree → O C) :=
  II155.i C ((wt C (g.columns.site i) (t.A (g.columns.block i).1) *
    (q : RatFunc C)^g.columns.order i)^(l^n)) * x (II159.pos g a gp i).1 +
  if g.columns.order i = 0 then
    ∑ v, II155.i C (vmat C d (wt C (g.columns.site i) (t.B (g.columns.block i).1))
      n (II159.pos g a gp i).1 v) * (x v)^l
  else 0

theorem solveOrbit (cop : Nat.Coprime q l) (tests : II106.tests C t)
    (n : ℕ) (z : Fin g.columns.count → O C) :
    ∃ x : Fin g.columns.count → O C, ∀ i,
      diag g a gp i n (fun v => x (shift g a gp i v)) = z i := by
  have H (i : Fin g.columns.count) : ∃ x : Fin d.P.natDegree → O C,
      ∀ v, diag g a gp (shift g a gp i v) n x = z (shift g a gp i v) := by
    let c := (g.columns.block i).1
    have nz := (mul_ne_zero_iff.mp (tests.1 c)).1
    have A := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).1
    have B := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).2
    let D := (wt C (g.columns.site i) (t.A c) * (q : RatFunc C)^g.columns.order i)^(l^n)
    have ne : (q : RatFunc C) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff (RatFunc C) l]
      exact hp.out.coprime_iff_not_dvd.mp cop.symm
    have nw : D ≠ 0 := pow_ne_zero _ (mul_ne_zero A (pow_ne_zero _ ne))
    by_cases h : g.columns.order i = 0
    · obtain ⟨x,hx⟩ := mooreApply C d n D _ nw B (fun v => z (shift g a gp i v))
      refine ⟨x,fun v => ?_⟩
      obtain ⟨b,s,o,_,p⟩ := sib_fields g a gp i (v,(II159.pos g a gp i).2)
      unfold diag shift
      rw [b,s,o,p,ite_eq_left h]
      exact hx v
    · have hD : II155.i C D ≠ 0 := (map_ne_zero_iff _ (II155.i C).injective).mpr nw
      refine ⟨fun v => z (shift g a gp i v) / II155.i C D, fun v => ?_⟩
      obtain ⟨b,s,o,_,p⟩ := sib_fields g a gp i (v,(II159.pos g a gp i).2)
      unfold diag shift
      rw [b,s,o,p,ite_eq_right h,add_zero]
      exact mul_div_cancel₀ _ hD
  choose X hX using H
  let root (i : Fin g.columns.count) : Fin d.P.natDegree :=
    ⟨0,Nat.zero_lt_of_lt (II159.pos g a gp i).1.isLt⟩
  refine ⟨fun i => X (shift g a gp i (root i)) (II159.pos g a gp i).1,fun i => ?_⟩
  have E := hX (shift g a gp i (root i)) (II159.pos g a gp i).1
  rw [shift_shift,shift_same] at E
  simp only [shift_shift,shift_pos]
  exact E
end II164
