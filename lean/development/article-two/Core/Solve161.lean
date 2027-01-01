import Core.Diag161
import Core.Integral161
import Core.Pivot161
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

variable {C : Type} [Field C] [Algebra (ZMod l) C] [CharP C l]

variable (r : II156.LocalRows C g.columns.dim) (rep : Represents g a gp r)
def prior (i : Fin g.columns.count) (n : ℕ) :=
  ∀ k, lower g.columns i n k →
    IsIntegral (out r.coords) (Xs g.columns C k)
include rep in
theorem headInt (hn : n < g.columns.len i) (ih : prior g r i n) :
    IsIntegral (out r.coords)
     (MvPolynomial.C ((wt C (g.columns.site i) (t.A (g.columns.block i).1) *
      (q : RatFunc C)^g.columns.order i)^(l^n)) * cell g.columns i n C +
      (if g.columns.order i = 0 then
        ∑ v, MvPolynomial.C (vmat C d (wt C (g.columns.site i) (t.B (g.columns.block i).1))
          n (II159.pos g a gp i).1 v) *
          cell g.columns (sibling g a gp i (v,(II159.pos g a gp i).2)) n C ^ l
        else 0)) := by
  let k := g.columns.index.symm ⟨i,⟨n,hn⟩⟩
  have E := isolate g a gp i n C r rep hn
  dsimp only at E
  rw [shortSum,farSum] at E
  rw [← E]
  have h : IsIntegral (out r.coords) (r.coords k) :=
    isIntegral_algebraMap (R:=out r.coords)
      (x:=⟨r.coords k,Algebra.subset_adjoin (Set.mem_range_self k)⟩)
  exact h.sub (mask r.coords (lower g.columns i n) ih (r.coords k))

include rep in
theorem solve (hn : n < g.columns.len i) (ih : prior g r i n)
    (cop : Nat.Coprime q l) (tests : II106.tests C t) :
    IsIntegral (out r.coords) (cell g.columns i n C) := by
  let c := (g.columns.block i).1
  have nz := (mul_ne_zero_iff.mp (tests.1 c)).1
  have A := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).1
  have B := wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).2
  by_cases h : g.columns.order i = 0
  · let z := II159.pos g a gp i
    let x := fun v : Fin d.P.natDegree =>
      cell g.columns (sibling g a gp i (v,z.2)) n C
    let F := RatFunc C
    let : CharP (Poly C g.columns) l :=
      (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
        rw [← map_natCast (MvPolynomial.C : F →+* Poly C g.columns),CharP.cast_eq_zero,map_zero])
    let M := Matrix.of (vmat C d (wt C (g.columns.site i) (t.B c)) n)
    have inv : IsUnit M := pivot d.P d.p d.p0 d.unit
      (RatFunc.C.comp (redCoeffs l j C)) _ B n
    suffices E : IsIntegral (out r.coords) (x z.1) by
      unfold x at E
      rw [Prod.mk.eta,sib_self] at E
      exact E
    apply block (l:=l) (out r.coords) M inv (wt C (g.columns.site i) (t.A c) ^ (l^n)) x
    intro v
    obtain ⟨hb,hs,ho,hl,hz⟩ := sib_fields g a gp i (v,z.2)
    have hp' : prior g r (sibling g a gp i (v,z.2)) n := by
      intro k hk
      apply ih k
      simp only [lower,ho,sibW] at hk
      exact hk
    have H := headInt g a gp _ n r rep (hl.trans_gt hn) hp'
    simp only [hb,hs,ho,h,hz,ite_true,pow_zero,mul_one,sib_sib] at H
    exact H
  have E := headInt g a gp i n r rep hn ih
  rw [ite_eq_right h,add_zero] at E
  let w := (wt C (g.columns.site i) (t.A c) * (q : RatFunc C)^g.columns.order i)^(l^n)
  have ne : (q : RatFunc C) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff (RatFunc C) l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  have nw : w ≠ 0 := pow_ne_zero _ (mul_ne_zero A (pow_ne_zero _ ne))
  have hi : IsIntegral (out r.coords) (MvPolynomial.C w⁻¹ : Poly C g.columns) :=
    isIntegral_algebraMap (R:=out r.coords) (x:=algebraMap (RatFunc C) (out r.coords) w⁻¹)
  change IsIntegral _ (MvPolynomial.C w * cell g.columns i n C) at E
  have H := hi.mul E
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nw,map_one,one_mul] at H
  exact H

include rep in
theorem allInt (cop : Nat.Coprime q l) (tests : II106.tests C t)
    (k : Fin g.columns.dim) : IsIntegral (out r.coords) (Xs g.columns C k) := by
  let b := g.columns.index k
  have E : cell g.columns b.1 b.2.val C = Xs g.columns C k := by
    unfold cell vec
    rw [WittVector.coeff_mk,dite_eq_left b.2.isLt]
    change Xs _ _ (g.columns.index.symm (g.columns.index k)) = _
    rw [Equiv.symm_apply_apply]
  rw [← E]
  apply solve g a gp _ _ r rep b.2.isLt _ cop tests
  intro u hu
  exact allInt cop tests u
termination_by ((g.columns.index k).2.val,g.columns.order (g.columns.index k).1,
  g.columns.wpos (g.columns.index k).1)
decreasing_by
  unfold lower at hu
  dsimp only [b] at hu
  rcases hu with h|⟨h,h'|⟨h',h''⟩⟩
  · exact Prod.Lex.left _ _ h
  · rw [h]; exact Prod.Lex.right _ (Prod.Lex.left _ _ h')
  · rw [h,h']; exact Prod.Lex.right _ (Prod.Lex.right _ h'')

include rep in
theorem systemFinite (cop : Nat.Coprime q l) (tests : II106.tests C t) :
    (MvPolynomial.aeval (R:=RatFunc C) r.coords).toRingHom.Finite :=
  II161.finite r.coords (allInt g a gp r rep cop tests)
