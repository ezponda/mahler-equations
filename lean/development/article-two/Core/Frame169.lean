import Core.Matrix169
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

structure Frame (d : Pair l j T J) (w : Setup C q) where
  B : ℕ → Mat d (O C)
  D : ℕ → Mat d (O C)
  inv : ∀ n, B n * D n = 1
  rev : ∀ n, D n * B n = 1
  fix : ∀ n i v, w.σ (B n i v) = B n i v
  tw : ∀ n i v, (∑ k, B n i k * (II168.mat d w k v)^(l^n)) = (B n i v)^l

variable [CharP (O C) l] [IsAlgClosed C]

omit [CharP (O C) l] in
theorem frame (d : Pair l j T J) : Nonempty (Frame d w) := by
  obtain ⟨η,_,inv,tw⟩ := II164.moore (l:=l) d.P d.p d.p0 d.unit (redCoeffs l j C)
  let h (n : ℕ) := w.world.c.comp (iterateFrobenius C l n)
  let B (n : ℕ) := Matrix.of fun i k : Fin d.P.natDegree => h n (η i ^ (l^k.val))
  have unit (n) : IsUnit (B n) := inv.map (h n).mapMatrix
  refine ⟨⟨B,fun n => (B n)⁻¹,fun n => Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp (unit n)),fun n => Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (unit n)),fun n i k => w.world.fix _,?_⟩⟩
  intro n i v
  have E := congrArg (h n) (tw i v)
  simp only [map_sum,map_mul,map_pow] at E
  have H (k) : II168.mat d w k v ^ (l^n) = h n (redCoeffs l j C (mulX d.P k v)) := by
    unfold h II168.mat U
    simp only [RingHom.comp_apply,Matrix.of_apply,iterateFrobenius_def,map_pow]
  simp only [H,B,Matrix.of_apply,map_pow]
  exact E

omit [CharZero K] in
theorem lowerHt (s : Columns l j G) (x y : Fin s.dim) (h : lev s x < lev s y) :
    ht s x < ht s y := lower_height s _ _ x (Or.inl h)

omit [CharZero K] in
theorem tie (s : Columns l j G) (x y : Fin s.dim) (h : ht s x = ht s y) :
    lev s x = lev s y ∧ s.order (col s x) = s.order (col s y) := by
  have H : ¬ lower s (col s x) (lev s x) y :=
    fun e => (ne_of_lt (lower_height s _ _ _ e)) h.symm
  have K : ¬ lower s (col s y) (lev s y) x :=
    fun e => (ne_of_lt (lower_height s _ _ _ e)) h
  simp only [lower,lev,col] at H K ⊢
  omega

variable {w : Setup C q} (f : Frame d w)

def mix (x : Key g → O C) := changeV g a gp f.B x
def unmix (x : Key g → O C) := changeV g a gp f.D x

omit [CharP C l] [CharP (O C) l] [IsAlgClosed C] in
theorem undo (x : Key g → O C) :
    unmix g a gp f (mix g a gp f x) = x := inverse g a gp _ _ f.rev x

omit [CharP C l] [CharP (O C) l] [IsAlgClosed C] in
theorem redo (x : Key g → O C) :
    mix g a gp f (unmix g a gp f x) = x := inverse g a gp _ _ f.inv x
end II169
