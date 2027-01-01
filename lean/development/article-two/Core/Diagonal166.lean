import Core.Kernel166
import Core.Minimum166
import Core.Projection166
import Core.Scalar166
noncomputable section
namespace II166
open II106 II150
variable {Ω C E : Type} [Field Ω] [Field C] [Field E] [IsAlgClosed Ω]
    {l q : ℕ} [hp : Fact l.Prime] [CharP C l] [CharP Ω l]
    {I : Type} {G : I → Type} {t : Data l q I G}
    (w : World C Ω E) (c : I) (m : ℕ)

theorem diagonal (h : Local21 t w) (cop : Nat.Coprime q l) (hm : valid l q m)
    {A B : ℕ → ℕ → Ω} (s : Shape w c m t A B) (j : ℕ) :
    KDense (fun x : Fin (j+1) → Ω => chain l A B (j+1) (w.σ ∘ x)) := by
  have ha (n : ℕ) : A n n ≠ 0 := by
    rw [s.diag]
    refine mul_ne_zero (pow_ne_zero _ ?_) (h.2.1 c m hm).1
    rw [Ne,CharP.cast_eq_zero_iff Ω l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  induction j with
  | zero => exact scalar w.σ A B (ha 0) s.start
  | succ j ih =>
    let n := j+1
    have hn : 1 ≤ n := Nat.succ_pos _
    let F := tower l w.σ A B (n+1)
    have pr := proj w.σ A B n s.tri (ha n) (s.rest n hn) ih
    intro P van
    by_contra nz
    obtain ⟨R,M,_,_,mon,deg,_,eq,lin⟩ :=
      minimum l (Fin.last n) (nilpotents F) pr ⟨P,nz,van⟩ w.σ (linearized l A B (n+1))
        (poly A B) (stable F) (A n n) (ha n) (lastAxis A B n s.tri (s.rest n hn))
    exact impossible w c m h cop hm s hn R M mon deg eq lin
end II166
