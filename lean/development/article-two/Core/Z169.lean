import Core.Point169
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
def Z {w : Setup C q} (f : Frame d w) (x : GW g.columns (O C)) (i : Key g) :=
  blend g a gp f (shifted g w x) i
end II169
