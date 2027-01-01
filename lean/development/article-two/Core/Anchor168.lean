import Core.Generic168
import Core.ZeroRow168
import Core.Constant168
import Core.Positive168
noncomputable section
namespace II168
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
    (w : Setup C q) [CharP C l]

abbrev Root (g : Grid t j u M J) := Σ b : activeBlocks u, g.Sites b
abbrev Plane (g : Grid t j u M J) (d : Pair l j T J) :=
  (Root g × Fin d.P.natDegree) × Fin d.Q.natDegree
def anchor (z : Plane g d) : Fin g.columns.count :=
  slot g a gp ((z.1.1,z.2),z.1.2,0)

theorem anchor_inj : Function.Injective (anchor g a gp) := by
  intro x y h
  have E := (slot g a gp).injective h
  cases x; cases y
  simp at E
  grind

theorem anchor_order (z : Plane g d) : g.columns.order (anchor g a gp z) = 0 := by
  simp [anchor]

theorem anchor_sib (z : Plane g d) (p : Rect d.P d.Q) :
    sibling g a gp (anchor g a gp z) p = anchor g a gp ((z.1.1,p.1),p.2) := by
  let y : Base g d × Axis d := ((z.1.1,z.2),z.1.2,0)
  let i := slot g a gp y
  let e : Inputs d g i := top (short t _) p
  have h : e.1.val = 1 ∨ e.1.val = l := .inl rfl
  have hj : e.2.2.2.val < J+1 := by
    change g.columns.order (anchor g a gp z) < J+1
    rw [anchor_order]
    omega
  have f := slot_wire g a gp y e h hj
  rw [(wired g a gp i e h).2.2 rfl] at f
  have Z : (⟨e.2.2.2.val,hj⟩ : Fin (J+1)) = 0 := Fin.ext (anchor_order g a gp z)
  rw [Z] at f
  exact f

theorem anchor_shift (z : Plane g d) (k : Fin d.P.natDegree) :
    shift g a gp (anchor g a gp z) k = anchor g a gp ((z.1.1,k),z.2) := by
  unfold shift
  rw [anchor_sib]
  simp [anchor]

def bs (u : Root g) := u.1.val
def ms (u : Root g) := u.2.val

omit [CharZero K] in
theorem uniqueRoot : Function.Injective (fun i => (bs g i,ms g i)) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  have e : b = c := Subtype.ext (congrArg Prod.fst h)
  subst c
  have f : x = y := Subtype.ext (congrArg Prod.snd h)
  subst y
  rfl

def Wt (P : I → Polynomial ℚ) (z : Root g) :=
  weightAt w.world (ms g z) (P (bs g z).1)

def origin (z : Plane g d) : O C :=
  let b := bs g z.1.1
  let m := ms g z.1.1
  if z.1.2.val = 0 ∧ z.2.val = 0 then
    weightAt w.world m (t.p b.1 b.2) / (1 - (w.world.x^m)^(t.a b.1 b.2))^(t.b b.1 b.2)
  else 0

def row (z : Plane g d) (v : Fin d.P.natDegree) := anchor g a gp ((z.1.1,v),z.2)

include rep in
theorem origin_eq (z : Plane g d) :
    project g (act (II155.i C) r 0) (anchor g a gp z) = origin g w z := by
  rw [constant g a gp r rep w _ (anchor_order g a gp z)]
  unfold anchor
  rw [slot_block,slot_site,slot_pos]
  rfl
end II168
