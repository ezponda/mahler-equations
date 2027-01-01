import Core.Z169
import Core.Axis169
noncomputable section
namespace II169
open II106 II150 II153 II154 II155 II156 II159 II164
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)

theorem shifted_add (w : Setup C q) (x y : GW g.columns (O C)) :
    shifted g w (x+y) = plus g.columns (shifted g w x) (w.world.inc ∘ dec g.columns y) := by
  have H : w.world.inc ∘ dec g.columns (x+y) =
      plus g.columns (w.world.inc ∘ dec g.columns x) (w.world.inc ∘ dec g.columns y) := by
    rw [dec_add]
    exact funext fun _ => II151.plusMap g.columns w.world.inc _ _ _
  apply Function.LeftInverse.injective (dec_enc g.columns)
  simp only [shifted,H,enc_add,add_assoc]

variable {w : Setup C q} (f : Frame d w)

theorem Zzero : Z g a gp f 0 = blend g a gp f (point g.columns w.world) := by
  have E : shifted g w 0 = point g.columns w.world := by
    apply Function.LeftInverse.injective (dec_enc g.columns)
    have h : w.world.inc ∘ dec g.columns 0 = 0 := by ext; simp [dec_zero]
    rw [shifted,h,enc_add,enc_zero,add_zero]
  exact congrArg (blend g a gp f) E

variable [CharP (O C) l]
theorem Zpure (k : Key g) (x : band g a gp f k) (i : Key g)
    (hi : ht g.columns i ≤ ht g.columns k) :
    Z g a gp f x.val i = Z g a gp f 0 i +
      if i=k then w.world.inc (readOut g a gp f k x) else 0 := by
  have eq (b : Key g) (hb : ht g.columns b ≤ ht g.columns k) :
      shifted g w x.val b - shifted g w 0 b = w.world.inc (dec g.columns x.val b) := by
    unfold shifted
    rw [plusDiff]
    · simp [dec_zero]
    · exact fun _ _ => rfl
    intro u hu
    simp [dec_zero,bandLow g a gp f k x u ((lowerHt _ _ _ hu).trans_le hb)]
  have he : Z g a gp f x.val i - Z g a gp f 0 i =
      w.world.inc (mix g a gp f (dec g.columns x.val) i) := by
    simp only [Z,blend,mix,changeV,Matrix.map_apply,map_sum,map_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [← mul_sub,eq _ ((ht_move g a gp i v).le.trans hi)]
  rw [add_comm]
  apply sub_eq_iff_eq_add.mp
  rw [he]
  split
  · subst i; rfl
  · rename_i h
    rw [(mem_band g a gp f k _).mp x.property i hi h,map_zero]
end II169
