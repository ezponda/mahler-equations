import Core.Return177
noncomputable section
namespace II178
open MvPolynomial
theorem ideal {K : Type} [Field K] [Algebra K ℂ] (x y z u : ℂ) (a c r : K)
    (ind : AlgebraicIndependent K ![x,y,z])
    (e : u = algebraMap K ℂ r + algebraMap K ℂ a*x + algebraMap K ℂ c*z) :
    RingHom.ker (aeval (R:=K) ![u,x,z]) =
      Ideal.span {X 0 - (C r + C a * X 1 + C c * X 2)} := by
  let R := MvPolynomial (Fin 3) K
  let g : R := X 0 - (C r + C a * X 1 + C c * X 2)
  let J : Ideal R := Ideal.span {g}
  let f : R →ₐ[K] R := aeval ![C r + C a * X 0 + C c * X 2, X 0, X 2]
  let s : R →ₐ[K] R := aeval ![X 1, X 1, X 2]
  have ef : (aeval (R:=K) ![x,y,z]).comp f = aeval (R:=K) ![u,x,z] := by
    ext i
    fin_cases i <;> simp [f,e]
  let π := Ideal.Quotient.mkₐ K J
  have zero : π g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have es : π.comp (s.comp f) = π := by
    ext i
    fin_cases i
    · have h := (sub_eq_zero.mp (show π (X 0) - π (C r + C a * X 1 + C c * X 2) = 0 by
        rw [← map_sub]; exact zero)).symm
      simpa [s,f,R] using h
    · simp [s,f,R]
    · simp [s,f,R]
  apply le_antisymm
  · intro P hP
    rw [RingHom.mem_ker,← ef,AlgHom.comp_apply] at hP
    have H : f P = 0 := ind (hP.trans (map_zero _).symm)
    change P ∈ J
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π P = 0
    rw [← es,AlgHom.comp_apply,AlgHom.comp_apply,H,map_zero,map_zero]
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    apply RingHom.mem_ker.mpr
    simp [e]
end II178
