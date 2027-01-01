import Core.Return168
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

abbrev Key (g : Grid t j u M J) := Fin g.columns.dim
abbrev V (d : Pair l j T J) := Fin d.P.natDegree
abbrev col (s : Columns l j G) (k : Fin s.dim) := (s.index k).1
abbrev lev (s : Columns l j G) (k : Fin s.dim) := (s.index k).2.val
def ht (s : Columns l j G) (k : Fin s.dim) := height s (col s k) (lev s k)
def idx (k : Key g) : V d := (II159.pos g a gp (col g.columns k)).1

def move (k : Key g) (v : V d) : Key g :=
  g.columns.index.symm ⟨shift g a gp (col g.columns k) v,
    ⟨lev g.columns k,by
      unfold shift
      rw [(sib_fields g a gp _ _).2.2.2.1]
      exact (g.columns.index k).2.isLt⟩⟩

theorem col_move (k : Key g) (v : V d) :
    col g.columns (move g a gp k v) = shift g a gp (col g.columns k) v := by
  unfold col move
  rw [Equiv.apply_symm_apply]

theorem lev_move (k : Key g) (v : V d) :
    lev g.columns (move g a gp k v) = lev g.columns k := by
  unfold lev move
  rw [Equiv.apply_symm_apply]

theorem idx_move (k : Key g) (v : V d) :
    idx g a gp (move g a gp k v) = v := by
  rw [idx,col_move,shift_pos]

theorem ht_move (k : Key g) (v : V d) :
    ht g.columns (move g a gp k v) = ht g.columns k := by
  rw [ht,col_move,lev_move,shift_height]; rfl

omit [CharZero K] in
theorem keyext (s : Columns l j G) (x y : Fin s.dim)
    (h : col s x = col s y) (e : lev s x = lev s y) : x = y := by
  apply s.index.injective
  apply Sigma.ext h
  have aux {a b : ℕ} (i : Fin a) (j : Fin b) (h : a = b) (v : i.val = j.val) :
      HEq i j := by subst b; exact heq_of_eq (Fin.ext v)
  exact aux _ _ (congrArg s.len h) e

theorem move_move (k : Key g) (v u : V d) :
    move g a gp (move g a gp k v) u = move g a gp k u := by
  apply keyext g.columns
  · rw [col_move,col_move,col_move,shift_shift]
  · rw [lev_move,lev_move,lev_move]

theorem move_self (k : Key g) : move g a gp k (idx g a gp k) = k := by
  apply keyext g.columns
  · rw [col_move,idx,shift_same]
  · rw [lev_move]

theorem order_move (k : Key g) (v : V d) :
    g.columns.order (col g.columns (move g a gp k v)) = g.columns.order (col g.columns k) := by
  rw [col_move]
  exact (sib_fields g a gp _ _).2.2.1

variable {A : Type} [CommRing A]
abbrev Mat (d : Pair l j T J) (A : Type) := Matrix (V d) (V d) A

def changeV (B : ℕ → Mat d A) (x : Key g → A) (k : Key g) :=
  ∑ v, B (lev g.columns k) (idx g a gp k) v * x (move g a gp k v)

theorem inverse (B D : ℕ → Mat d A) (inv : ∀ n, B n * D n = 1) (x : Key g → A) :
    changeV g a gp B (changeV g a gp D x) = x := by
  funext k
  simp only [changeV,lev_move,idx_move,move_move]
  let n := lev g.columns k
  let f := fun v => x (move g a gp k v)
  change (B n).mulVec ((D n).mulVec f) (idx g a gp k) = x k
  rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec]
  exact congrArg x (move_self g a gp k)
end II169
