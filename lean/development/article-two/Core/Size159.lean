import Core.Flat159
noncomputable section
namespace II159
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

open II154.Raw
variable {R : Subring K}

open II157 II119

open II154
variable {T : Tags N G} {d : Pair l j T J}

theorem uniform (t : Data l q I G) (d : Pair l j T J) :
    ∃ B : ℕ, ∀ b ∈ projected T, ∀ k ≤ J, ∀ z : Rect d.P d.Q,
      (∃ h p : Polynomial (base l j), h.coeff 0 = 1 ∧ h.natDegree ≤ B ∧ p.natDegree ≤ B ∧
        (h : PowerSeries (base l j)) * diff k (src j d.P d.Q t b.1 b.2 z) =
          (p : PowerSeries (base l j))) ∧
      (∀ e : Terms t d b.1 k, (factor t d b.1 k z e).natDegree ≤ B) := by
  let U := ↥(projected T) × Fin (J+1) × Rect d.P d.Q
  have clear (u : U) := srcClear j d.P d.Q t u.1.val.1 u.1.val.2 u.2.2 u.2.1.val
  choose h p hp' using clear
  let deg (u : U) (e : Terms t d u.1.val.1 u.2.1.val) :=
    (factor t d u.1.val.1 u.2.1.val u.2.2 e).natDegree
  let bound (u : U) := max (max (h u).natDegree (p u).natDegree) (univ.sup (deg u))
  refine ⟨univ.sup bound, ?_⟩
  intro b hb k hk z
  let u : U := (⟨b,hb⟩,⟨k,by omega⟩,z)
  have he : bound u ≤ univ.sup bound := le_sup (f := bound) (mem_univ u)
  have hl := (max_le_iff.mp he)
  have hm := max_le_iff.mp hl.1
  refine ⟨⟨h u,p u,(hp' u).1,hm.1,hm.2,(hp' u).2⟩,fun e => ?_⟩
  exact (le_sup (f := deg u) (mem_univ e)).trans hl.2

end II159
