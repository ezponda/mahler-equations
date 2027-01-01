import Core.Top169
import Core.Lift169
noncomputable section
namespace II169
open II151 II162 II161 II106 II150 II153 II154 II155 II156 II159 II164
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l] [CharP (O C) l] [IsAlgClosed C]
    (f : Frame d w) (k : Key g)

omit [CharZero K] [CharP (O C) l] [IsAlgClosed C] [CharP C l] [Algebra (ZMod l) C] in
theorem advance_eq (x : Key g → O C) :
    act (II155.i C) r (w.world.σ ∘ x) =
      plus g.columns (advance g.columns r w x) (act (II155.i C) r 0) := by
  let s := g.columns
  let A := act (II155.i C) r
  change A (w.world.σ ∘ x) = plus s (advance s r w x) (A 0)
  funext k
  rw [← pack_coeff s (A (w.world.σ ∘ x)) k,← pack_coeff s (plus s _ _) k,pack_add]
  congr 1
  change _ = pack s (coords s (vec s (phi w.world (r.sys 0) (w.world.σ ∘ x)) -
    vec s (phi w.world (r.sys 0) 0))) _ + _
  rw [phiAct,phiAct,pack,pack,truncCoords,Pi.sub_apply,map_sub,pack,sub_add_cancel]

include rep in
omit [CharP (O C) l] [IsAlgClosed C] in
theorem lowAdvance (x : Key g → O C) (hx : ∀ j, ht g.columns j < ht g.columns k → x j = 0)
    (i : Key g) (hi : ht g.columns i < ht g.columns k) :
    advance g.columns r w x i = 0 := by
  let s := g.columns
  let A := act (II155.i C) r
  let z := w.world.σ ∘ x
  have hz (j) (hj : ht s j < ht s k) : z j = 0 := by simp [z,hx j hj]
  have eq (b : Key g) (hb : ht s b < ht s k) : A z b = A 0 b := by
    have H := head g a gp r rep b z
    have mask : II164.masked s (col s b) (lev s b) z = 0 := by
      funext j
      unfold II164.masked
      split
      · exact hz j ((lower_height s _ _ j (by assumption)).trans hb)
      · rfl
    have M (v) : z (move g a gp b v) = 0 := hz _ ((ht_move g a gp b v).trans_lt hb)
    rw [mask] at H
    exact sub_eq_zero.mp (by simpa [II164.diag,M,zero_pow hp.out.ne_zero] using H)
  induction i using WellFounded.induction (measure (ht s)).wf with
  | h i ih =>
    have diff := plusDiff s i (advance s r w x) (advance s r w 0) (A 0) (A 0)
      (fun j hj => by
        have L := lowerHt s j i hj
        rw [advance_zero g r w]; exact ih j L (L.trans hi)) (fun _ _ => rfl)
    rw [← advance_eq g r w,← advance_eq g r w,advance_zero g r w] at diff
    have t0 : w.world.σ ∘ (0 : Key g → O C) = 0 := by ext; simp
    rw [t0] at diff
    have H := eq i hi
    unfold A z at H
    rw [H] at diff
    simpa using diff.symm

include rep in
omit [IsAlgClosed C] in
theorem leadAdvance (hk : g.columns.order (col g.columns k) = 0)
    (x : Key g → O C) (hx : ∀ j, ht g.columns j < ht g.columns k → x j = 0) :
    mix g a gp f (advance g.columns r w x) k =
    weight g w t.A k * w.σ (mix g a gp f x k) + weight g w t.B k * (w.σ (mix g a gp f x k))^l := by
  let s := g.columns
  let A := act (II155.i C) r
  let z := w.world.σ ∘ x
  have E := top g a gp r rep w f k hk z
  have sigma : mix g a gp f z k = w.σ (mix g a gp f x k) := by
    simp only [mix,changeV,map_sum,map_mul,f.fix]
    rfl
  have T : tail g r (0 : Key g → O C) = A 0 := by
    funext j
    have H : II164.masked s (col s j) (lev s j) (0 : Key g → O C) = 0 := by ext; simp [II164.masked]
    unfold tail
    rw [H]
  rw [tailEq g a gp r rep w f k hk z 0 (fun j hj => by simp [z,hx j.val hj]),T,sigma] at E
  rw [← E]
  simp only [mix,changeV,← Finset.sum_sub_distrib,← mul_sub]
  apply Finset.sum_congr rfl
  intro v _
  let b := move g a gp k v
  have diff := plusDiff s b (advance s r w x) (advance s r w 0) (A 0) (A 0)
    (fun j hj => by
      rw [advance_zero g r w]
      exact lowAdvance g a gp r rep w k x hx j ((lowerHt s j b hj).trans_eq (ht_move g a gp k v)))
    (fun _ _ => rfl)
  rw [← advance_eq g r w,← advance_eq g r w,advance_zero g r w] at diff
  have t0 : w.world.σ ∘ (0 : Key g → O C) = 0 := by ext; simp
  rw [t0,Pi.zero_apply,sub_zero,sub_self,add_zero] at diff
  rw [diff]

include rep in
theorem pure (hk : g.columns.order (col g.columns k) = 0)
    (cop : Nat.Coprime q l) (tests : II106.tests C t)
    (x : band g a gp f k) (y : O C)
    (hy : weight g w t.A k*w.σ y + weight g w t.B k*(w.σ y)^l = readOut g a gp f k x) :
    ∃ z : band g a gp f k, readOut g a gp f k z = y ∧
      hom g a gp r rep w z.val = x.val := by
  apply pureLift g a gp r rep w f k cop tests _ _ _ (leadAdvance g a gp r rep w f k hk)
    (lowAdvance g a gp r rep w k) x y hy
  intro i hi
  exact ⟨_,_,fun x hx => leadAdvance g a gp r rep w f i ((tie _ i k hi).2.trans hk)
    x (fun j hj => hx j (hj.trans_eq hi))⟩
end II169
