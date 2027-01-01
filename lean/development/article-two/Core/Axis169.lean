import Core.Frame169
import Core.Solve169
import Core.Shift169
noncomputable section
namespace II169
open II105 II106 II108 II150 II151 II153 II155 II156 II161 Finset MvPolynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II164 II166 II154 II159 II162
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    {s : Columns l j G} {i : Fin s.count}

variable (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
variable {w : Setup C q} (f : Frame d w) (k : Key g)

private def inBand (x : GW g.columns (O C)) :=
  ∀ i : Key g, ht g.columns i ≤ ht g.columns k → i ≠ k → mix g a gp f (dec g.columns x) i = 0

private theorem lowRaw (x : GW g.columns (O C)) (h : inBand g a gp f k x)
    (i : Key g) (hi : ht g.columns i < ht g.columns k) :
    dec g.columns x i = 0 := by
  rw [← undo g a gp f (dec g.columns x),unmix,changeV]
  apply Finset.sum_eq_zero
  intro v _
  have lt := lt_of_eq_of_lt (ht_move g a gp i v) hi
  rw [h _ lt.le (ne_of_apply_ne _ lt.ne),mul_zero]

private theorem mixPlus (x y : GW g.columns (O C))
    (hx : inBand g a gp f k x) (hy : inBand g a gp f k y)
    (i : Key g) (hi : ht g.columns i ≤ ht g.columns k) :
    mix g a gp f (dec g.columns (x+y)) i =
    mix g a gp f (dec g.columns x) i + mix g a gp f (dec g.columns y) i := by
  simp only [dec_add,mix,changeV,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have low (j) (hj : lev g.columns j < lev g.columns (move g a gp i v)) :
      ht g.columns j < ht g.columns k := by
    rw [lev_move] at hj
    exact (lowerHt _ _ _ hj).trans_le hi
  rw [plusZero _ _ _ _ (fun j hj => lowRaw g a gp f k x hx j (low j hj))
      (fun j hj => lowRaw g a gp f k y hy j (low j hj)),mul_add]

private theorem bandAdd (x y : GW g.columns (O C))
    (hx : inBand g a gp f k x) (hy : inBand g a gp f k y) :
    inBand g a gp f k (x+y) := by
  intro i hi ne
  rw [mixPlus g a gp f k x y hx hy i hi,hx i hi ne,hy i hi ne,add_zero]

private theorem bandZero : inBand g a gp f k 0 := by
  intro i _ _
  simp [dec_zero,mix,changeV]

variable [CharP (O C) l]
def band : AddSubgroup (GW g.columns (O C)) where
  carrier := {x | inBand g a gp f k x}
  zero_mem' := bandZero g a gp f k
  add_mem' := fun hx hy => bandAdd g a gp f k _ _ hx hy
  neg_mem' := by
    intro x hx
    let s := g.columns
    let N := Finset.univ.sup s.len
    have bound (i) : s.len i ≤ N := Finset.le_sup (f:=s.len) (Finset.mem_univ i)
    have annih : (l^N : ℕ) • x = 0 := by
      funext i
      apply TruncatedWittVector.ext
      intro a
      have ha := a.isLt.trans_le (bound i)
      obtain ⟨u,hu⟩ := WittVector.truncate_surjective l (s.len i) (O C) (x i)
      rw [Pi.smul_apply,← hu,nsmul_eq_mul,Nat.cast_pow,mul_comm,
        ← map_natCast (WittVector.truncate (s.len i)) l,← map_pow,← map_mul,WittVector.coeff_truncate,
        WittVector.mul_pow_charP_coeff_zero _ ha,Pi.zero_apply,TruncatedWittVector.coeff_zero]
    have mul (n : ℕ) : inBand g a gp f k (n • x) := by
      induction n with
      | zero => rw [zero_smul];exact bandZero g a gp f k
      | succ n ih => rw [succ_nsmul]; exact bandAdd g a gp f k _ _ ih hx
    have e : (l^N-1 : ℕ) • x = -x := by
      apply eq_neg_of_add_eq_zero_left
      rw [← succ_nsmul,Nat.sub_add_cancel (pow_pos hp.out.pos N),annih]
    rw [← e];exact mul _

theorem mem_band (x : GW g.columns (O C)) : x ∈ band g a gp f k ↔
    ∀ i : Key g, ht g.columns i ≤ ht g.columns k → i ≠ k → mix g a gp f (dec g.columns x) i = 0 := Iff.rfl

def readOut : band g a gp f k →+ O C :=
  AddMonoidHom.mk' (fun x => mix g a gp f (dec g.columns x.val) k) (fun x y =>
    mixPlus g a gp f k _ _ x.property y.property k le_rfl)

theorem bandLow (x : band g a gp f k) (i : Key g) (hi : ht g.columns i < ht g.columns k) :
    dec g.columns x.val i = 0 := lowRaw g a gp f k _ x.property i hi

theorem bandNull (hk : 0 < lev g.columns k) (x : band g a gp f k) : first g.columns x.val = 0 := by
  funext i
  change (vec g.columns (dec g.columns x.val) i).coeff 0 = 0
  rw [vec,WittVector.coeff_mk,dite_eq_left (g.layout i).2.1]
  apply bandLow g a gp f k x
  apply lowerHt
  rw [lev,Equiv.apply_symm_apply]
  exact hk

end II169
