import Core.Frame169
import Core.Support169
import Core.Shift169
noncomputable section
namespace II169
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II164 II166 II168 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

def weight (_w : Setup C q) (P : I → Polynomial ℚ) (k : Key g) :=
  II155.i C (wt C (g.columns.site (col g.columns k))
    (P (g.columns.block (col g.columns k)).1)) ^ (l ^ lev g.columns k)

omit [CharP C l] [Algebra (ZMod l) C] in
theorem weight_move (P : I → Polynomial ℚ) (k : Key g) (v : V d) :
    weight g w P (move g a gp k v) = weight g w P k := by
  obtain ⟨b,s,_⟩ := sib_fields g a gp (col g.columns k)
    (v,(II159.pos g a gp (col g.columns k)).2)
  unfold weight
  rw [lev_move,col_move,shift,b,s]

omit [CharZero K] [Algebra (ZMod l) C] [CharP C l] in
theorem weight_ne (test : tests C t) (k : Key g) :
    weight g w t.A k ≠ 0 ∧ weight g w t.B k ≠ 0 := by
  let i := col g.columns k
  have nz := (mul_ne_zero_iff.mp (test.1 (g.columns.block i).1)).1
  constructor
  · exact pow_ne_zero _ ((map_ne_zero (II155.i C)).mpr
      (wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).1))
  · exact pow_ne_zero _ ((map_ne_zero (II155.i C)).mpr
      (wt_ne C _ _ (g.columns.pos i) (mul_ne_zero_iff.mp nz).2))

include rep in
theorem head (k : Key g) (x : Key g → O C) :
    act (II155.i C) r x k -
      act (II155.i C) r (II164.masked g.columns (col g.columns k) (lev g.columns k) x) k =
    II164.diag g a gp (col g.columns k) (lev g.columns k) (fun v => x (move g a gp k v)) := by
  have E := II164.diagonal g a gp r rep (col g.columns k) (lev g.columns k)
    (g.columns.index k).2.isLt x
  dsimp only at E
  have H (v) : (vec g.columns x (shift g a gp (col g.columns k) v)).coeff (lev g.columns k)
      = x (move g a gp k v) := by
    have H := (sib_fields g a gp (col g.columns k)
      (v,(II159.pos g a gp (col g.columns k)).2)).2.2.2.1
    rw [vec,WittVector.coeff_mk,dite_eq_left (show lev g.columns k <
      g.columns.len (shift g a gp (col g.columns k) v) by
        unfold shift; rw [H]; exact (g.columns.index k).2.isLt)]
    rfl
  have Q : g.columns.index.symm ⟨col g.columns k,⟨lev g.columns k,(g.columns.index k).2.isLt⟩⟩ =
      k := g.columns.index.symm_apply_apply k
  simp only [H,Q] at E
  exact E

include rep in
theorem headOne (k : Key g) (hk : g.columns.order (col g.columns k) = 0)
    (x : Key g → O C) (v : V d) :
    let i := move g a gp k v
    act (II155.i C) r x i -
      act (II155.i C) r (II164.masked g.columns (col g.columns i) (lev g.columns i) x) i =
    weight g w t.A k * x i + weight g w t.B k *
    ∑ j, (II168.mat d w v j)^(l^lev g.columns k) * (x (move g a gp k j))^l := by
  intro i
  rw [head g a gp r rep,II164.diag]
  have ho : g.columns.order (col g.columns i) = 0 :=
    (order_move g a gp k v).trans hk
  have E : (II159.pos g a gp (col g.columns i)).1 = v := idx_move g a gp k v
  rw [ite_eq_left ho,ho,pow_zero,mul_one,E,map_pow]
  rw [← weight_move g a gp w t.A k v,← weight_move g a gp w t.B k v]
  congr 1
  · rw [show move g a gp i v = i from (E ▸ move_self g a gp i)]
    rfl
  · rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold vmat weight i
    rw [move_move,lev_move,map_pow,map_mul,mul_pow]
    have H (x : C) : II155.i C (RatFunc.C x) = w.world.c x := rfl
    rw [H,mul_comm (_ ^ _) (_ ^ _),mul_assoc]
    rfl

variable (f : Frame d w) [CharP (O C) l]
def tail (x : Key g → O C) (k : Key g) :=
  act (II155.i C) r (II164.masked g.columns (col g.columns k) (lev g.columns k) x) k

include rep in
theorem top (k : Key g) (hk : g.columns.order (col g.columns k) = 0)
    (x : Key g → O C) :
    mix g a gp f (act (II155.i C) r x) k - mix g a gp f (tail g r x) k =
      weight g w t.A k * mix g a gp f x k + weight g w t.B k * (mix g a gp f x k)^l := by
  simp only [mix,changeV,← sum_sub_distrib,← mul_sub,tail]
  simp only [headOne g a gp r rep w k hk x,sum_pow_char,mul_pow,mul_add,sum_add_distrib]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← f.tw,sum_mul,mul_sum]
  apply sum_congr rfl
  intro b _
  ring

include rep in
omit [CharP (O C) l] in
theorem tailEq (k : Key g) (hk : g.columns.order (col g.columns k) = 0)
    (x y : Key g → O C)
    (h : ∀ i : II150.Scalar g.columns, ht g.columns i.val < ht g.columns k → x i.val = y i.val) :
    mix g a gp f (tail g r x) k = mix g a gp f (tail g r y) k := by
  unfold mix changeV
  apply sum_congr rfl
  intro v _
  congr 1
  apply support g a gp r rep w _ ((order_move g a gp k v).trans hk)
  intro i
  unfold II164.masked
  split
  · rename_i e
    apply h
    rw [← ht_move g a gp k v]
    exact lower_height _ _ _ _ e
  · rfl
end II169
