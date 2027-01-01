import Core.Eval159
import Core.Degree159
noncomputable section
namespace II159
open II150 II122 WittVector
variable {R K H L : Type} [CommRing R] [Field K] [Field H] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : H →+* L} {I : Type} {G : I → Type}
theorem varBound (f : R →+* K) (s : Columns l j G) (i : Fin s.count) (n d : ℕ) :
    let z := vec s (fun a => (MvPolynomial.X a : MvPolynomial (Fin s.dim) (PowerSeries R))) i
    bounded (toPoly K s.dim) (l^(n+1)) (MvPolynomial.map (PowerSeries.map f)
      (ghostComponent n (if d=l then WittVector.frobenius z else z))) := by
  intro z
  have hb (m : ℕ) : bounded (toPoly K s.dim) (l^m)
      (MvPolynomial.map (PowerSeries.map f) (ghostComponent m z)) := by
    have e {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) (y : WittVector l A) :
        ghostComponent m (WittVector.map g y) = g (ghostComponent m y) := by
      rw [ghostComponent_apply,ghostComponent_apply,wittPolynomial,MvPolynomial.aeval_sum,
        MvPolynomial.aeval_sum,map_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp [MvPolynomial.aeval_monomial]
    rw [← e]
    apply ghostBound
    intro k
    simp only [WittVector.map_coeff,z,vec,WittVector.coeff_mk]
    split
    · rename_i h
      exact ⟨MvPolynomial.X (some (s.index.symm ⟨i,⟨k,h⟩⟩)),by simp [toPoly],by simp⟩
    · exact ⟨0,by simp,by simp⟩
  split
  · rw [ghostComponent_frobenius]
    exact hb _
  exact bmono (hb n) (Nat.pow_le_pow_right hp.out.pos (by omega))
end II159
