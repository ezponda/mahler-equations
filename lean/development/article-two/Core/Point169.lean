import Core.Matrix169
import Core.Group169
import Core.Frame169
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

def blend (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    {w : Setup C q} (f : Frame d w) (x : Key g → E C) :=
  changeV g a gp (fun n => (f.B n).map w.world.inc) x

def shifted (g : Grid t j u M J) (w : Setup C q) (x : GW g.columns (O C)) :=
  plus g.columns (point g.columns w.world) (w.world.inc ∘ dec g.columns x)
end II169
