import ArticleOne.I4DescensoDetectRegular
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] {D : ℕ} {ρ δ m η : ℝ}

theorem topActive (P : MP I) (d : ℕ) (deg : P.totalDegree = d+1) :
    ∃ r, pderiv r (homogeneousComponent (d+1) P) ≠ 0 := by
  have ne : P.support.Nonempty := by
    by_contra h
    simp [totalDegree,Finset.not_nonempty_iff_eq_empty.mp h] at deg
  obtain ⟨e,he,eq⟩ := Finset.exists_mem_eq_sup P.support ne (fun d => d.sum fun _ n => n)
  have size : e.degree = d+1 := eq.symm.trans deg
  have top : homogeneousComponent (d+1) P ≠ 0 := by
    intro vanish
    have h := congrArg (fun R : MP I => R.coeff e) vanish
    exact (mem_support_iff.mp he) (by simpa [coeff_homogeneousComponent,size] using h)
  by_contra! h
  have hom : (homogeneousComponent (d+1) P).IsHomogeneous (d+1) :=
    homogeneousComponent_isHomogeneous _ _
  have E := hom.sum_X_mul_pderiv
  simp only [h,mul_zero,Finset.sum_const_zero,nsmul_eq_mul] at E
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) top) E.symm

structure Typed (L : Columns S I) (N K₀ F : ℕ) where
  row : ∀ r, L.f r ≠ 0 → RegularType L r N K₀ F

variable {N K₀ F : ℕ} {L : Columns S I}
omit [Fintype I] in
def Typed.weights (T : Typed L N K₀ F) (z : I) (Q : ℕ) (r : I) : ℚ :=
  if hz : L.f z = 0 then (if L.f r = 0 then L.psi r Q 1 else 0)
  else if hr : L.f r = 0 then 0 else
    (T.row r hr).hit (T.row z hz).seed (T.row z hz).k Q

omit [Fintype I] in
def Typed.rank (T : Typed L N K₀ F) (band : ℕ → Prop) : Prop :=
  ∀ z, Pi.single z (1:ℚ) ∈ Submodule.span ℚ (T.weights z '' {q | band q})

theorem Typed.select (T : Typed L N K₀ F) (band : ℕ → Prop) (rank : T.rank band)
    (P : MP I) (d : ℕ) (deg : P.totalDegree = d+1) :
    ∃ z Q, band Q ∧
      (∀ r, pderiv r (homogeneousComponent (d+1) P) ≠ 0 → L.f r ≤ L.f z) ∧
      gradient (T.weights z Q) (homogeneousComponent (d+1) P) ≠ 0 := by
  let H := homogeneousComponent (d+1) P
  obtain ⟨r,active⟩ := topActive P d deg
  let A := univ.filter fun s => pderiv s H ≠ 0
  obtain ⟨z,hz,max⟩ := A.exists_max_image L.f ⟨r,mem_filter.mpr ⟨mem_univ _,active⟩⟩
  let B : (I → ℚ) →ₗ[ℚ] MP I :=
    { toFun := fun v => gradient v H
      map_add' := by intro x y; simp [gradient,add_smul,sum_add_distrib]
      map_smul' := by intro c x; simp [gradient,mul_smul,Finset.smul_sum] }
  by_contra! none
  have incl : Submodule.span ℚ (T.weights z '' {q | band q}) ≤ LinearMap.ker B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    exact none z q hq (fun s hs => max s (mem_filter.mpr ⟨mem_univ _,hs⟩))
  have vanish : gradient (Pi.single z 1) H = 0 := incl (rank z)
  exact (mem_filter.mp hz).2 (by simpa [gradient,Pi.single_apply,ite_smul] using vanish)
end
end I4Descenso
