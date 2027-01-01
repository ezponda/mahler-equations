import ArticleOne.BIndependent
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {e : S → ℕ} {I J : Type} [Fintype I] [Fintype J] {α : K}

omit [Fintype I] in
theorem aff_independent (A : I → J → K) (c : I → K) (li : LinearIndependent K A)
    (x : I → ℂ) (y : J → ℂ) (ai : AlgebraicIndependent K y)
    (eq : ∀ i, x i = embed (c i) + ∑ j, embed (A i j)*y j) :
    AlgebraicIndependent K x := by
  rw [algebraicIndependent_iff_injective_aeval] at ai ⊢
  have E : (aeval y : MvPolynomial J K →ₐ[K] ℂ).comp (bind₁ (affine A c)) = aeval x := by
    ext i
    simp [affine,eq,embed]
  rw [← E]
  exact ai.comp (affine_inj A c li)

theorem normalized_independent (a : I → Weight S M b D) (hs : Bases S) (many : 2 ≤ S.card)
    (hm : 0 < M) (hb : 0 < b) (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (ha : InDisc α) (x : I → ℂ) (vx : Values (series a) α x) : AlgebraicIndependent K x := by
  obtain ⟨J,fin,v,int,li,p⟩ := integral_basis a hs norm
  choose A H using p
  let y := fun j => value (series v j) (embed α)
  have vy : Values (series v) α y := fun j => ((v j).converges _ ha.2).of_norm.hasSum
  have ai := integral_independent v hs many hm hb norm li int ha y vy
  have E (i : I) : ∑ j, A i j • periods.mkQ (v j).seq = periods.mkQ (a i).seq := by
    rw [← sub_eq_zero,← neg_eq_zero,neg_sub]
    simp only [← map_smul,← map_sum,← map_sub]
    apply (Submodule.Quotient.mk_eq_zero periods).mpr
    change Periodic _
    refine ⟨M,hm,?_⟩
    simpa [HasPeriod,Nat.ModEq] using H i
  have la : LinearIndependent K A := by
    rw [Fintype.linearIndependent_iff]
    intro c z
    apply Fintype.linearIndependent_iff.mp ((quotient_indep a).mpr ind) c
    simp_rw [← E,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Finset.sum_smul]
    have Z := congrFun z j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at Z
    rw [Z,zero_smul]
  have C (i : I) : ∃ c : K, x i = embed c + ∑ j, embed (A i j)*y j := by
    have r := periodic_rep hm (H i)
    have nz := q_nonzero ha hm
    let P := PowerSeries.trunc (M+1) (PowerSeries.mk (fun n =>
      (a i).seq n - ∑ j, A i j * (v j).seq n) * (1-PowerSeries.X^M))
    refine ⟨P.eval α / (1-α^M),sub_eq_iff_eq_add.mp ?_⟩
    apply regularSum (f := PowerSeries.mk (fun n => (a i).seq n - ∑ j, A i j * (v j).seq n))
      (α := α) ⟨P,_,r,by simpa using nz,by simp [div_mul_cancel₀ _ nz]⟩
    apply ((vx i).sub (linearSum vy (A i))).congr
    intro n
    simp [series,term,PowerSeries.smul_eq_C_mul,PowerSeries.coeff_C_mul,sub_mul,Finset.sum_mul]
  choose c hc using C
  exact aff_independent A c la x y ai hc
end I6B
