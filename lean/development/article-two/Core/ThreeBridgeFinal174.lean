import Core.ThreeBridge174
import Core.One174
import Core.TwoK174
namespace II174
open II106 II150 II155
variable {C I : Type} [Field C] [IsAlgClosed C] {q l : ℕ} [Fact l.Prime]
    [CharP C l] {G : I → Type}

theorem criterion (t : Data l q I G) (w : Setup C q) (cop : Nat.Coprime q l)
    (test : II106.tests C t) (curve : Curve C q) : Local21 t w.world := by
  refine ⟨rfl,weights t test w,k1 t test w cop,?_⟩
  intro i m hm
  have st := stableOfCurve w m hm.1 curve
  have hh := k2 t w cop test i m hm st
  exact ⟨hh.1,hh.2,k3 w t test i m hm (seriesDescent w m hm.1 st)⟩
end II174
