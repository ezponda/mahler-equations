import Core.Pole218
noncomputable section
namespace II218
open II106 II175 Polynomial
variable {K : Type} [Field K]
theorem clear (f : RatFunc K) (A B P : K[X]) (an : A ≠ 0) (ha : A.natDegree ≤ 1)
    (e : sig 3 f - rf B*f = rf P/rf A) :
    ∃ U : K[X], f = rf U ∧ A*(U.comp (X^3)-B*U) = P := by
  let D := f.denom
  let N := f.num
  let F := N.comp (X^3)
  let G := D.comp (X^3)
  have dn : D ≠ 0 := f.denom_ne_zero
  have gn : G ≠ 0 := by
    by_cases h : D.natDegree = 0
    · have h1 : D = 1 := by rw [eq_C_of_natDegree_eq_zero h,← h,coeff_natDegree,
        show D.leadingCoeff = 1 from f.monic_denom,map_one]
      simp [G,h1]
    exact ne_zero_of_natDegree_gt (show 0 < G.natDegree by rw [show G = D.comp (X^3) from rfl,natDegree_comp,natDegree_X_pow];omega)
  have cp : IsCoprime F G := by
    obtain ⟨a,b,h⟩ := f.isCoprime_num_denom
    refine ⟨a.comp (X^3),b.comp (X^3),?_⟩
    simpa [F,G,N,D,add_comp,mul_comp] using congrArg (fun p : K[X] => p.comp (X^3)) h
  let ι := algebraMap K[X] (RatFunc K)
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have dg := (map_ne_zero_iff ι inj).mpr gn
  have dd := (map_ne_zero_iff ι inj).mpr dn
  have da := (map_ne_zero_iff ι inj).mpr an
  have E : F*(A*D) = G*(P*D+B*N*A) := by
    change ι F / ι G - ι B * f = ι P / ι A at e
    rw [show f = ι N / ι D from f.num_div_denom.symm] at e
    apply inj
    simp only [map_mul,map_add]
    field_simp at e
    linear_combination e
  have dv : G ∣ A*D := cp.symm.dvd_of_dvd_mul_left ⟨_,E⟩
  have le := natDegree_le_of_dvd dv (mul_ne_zero an dn)
  rw [show G = D.comp (X^3) from rfl,natDegree_comp,natDegree_X_pow,natDegree_mul an dn] at le
  have h : D.natDegree = 0 := by omega
  have h1 : D = 1 := by rw [eq_C_of_natDegree_eq_zero h,← h,coeff_natDegree,
    show D.leadingCoeff = 1 from f.monic_denom,map_one]
  refine ⟨N,?_,?_⟩
  · have eq : ι N / ι D = f := f.num_div_denom
    rw [h1,map_one,div_one] at eq
    exact eq.symm
  · simp [G,h1,F] at E
    linear_combination E
theorem soluble : sig 3 (rf (X:K[X])) - rf X = rf ((1-X)*(X^3-X))/rf (1-X) := by
  have n : (1-X:K[X]) ≠ 0 := by intro h; have := congrArg (eval (0:K)) h; simp at this
  have nz : rf (1-X:K[X]) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr n
  rw [sigEq (by decide)]
  change II174.sub K _ (II174.embed K X) - _ = _
  rw [II174.sub_emb,expand_eq_comp_X_pow,X_comp,show rf ((1-X)*(X^3-X):K[X]) = rf (1-X) * (rf (X^3)-rf X) by simp [rf],mul_div_cancel_left₀ _ nz]
  rfl
theorem pair (u v : RatFunc K)
    (e : sig 3 u - u = rf ((1-X)*(X^3-X))/rf (1-X))
    (h : sig 3 v - rf (1-X)*v = rf 1/rf (1-X)*(u-(sig 3 u)^2)) : False := by
  have n : (1-X:K[X]) ≠ 0 := by intro h; have := congrArg (eval (0:K)) h; simp at this
  have d : (1-X:K[X]).natDegree ≤ 1 := by simpa using natDegree_sub_le (1:K[X]) X
  obtain ⟨U,eu,hu⟩ := clear u _ 1 ((1-X)*(X^3-X)) n d (by simpa [rf] using e)
  have he := mul_left_cancel₀ n hu
  let W := U-X
  have fix : W.comp (X^3) = W := by
    unfold W
    rw [sub_comp,X_comp]
    linear_combination he
  have z : W.natDegree = 0 := by
    have H := congrArg natDegree fix
    rw [natDegree_comp,natDegree_X_pow] at H
    omega
  let a := W.coeff 0
  have form : U = X+C a := by
    have b : U-X = C a := eq_C_of_natDegree_eq_zero z
    linear_combination b
  rw [eu,form,sigEq (by decide : 0 < 3) (rf (X+C a))] at h
  have S : II174.sub K (by decide : 0 < 3) (rf (X+C a)) = rf (X^3+C a) := by
    change II174.sub K _ (II174.embed K _) = _
    rw [II174.sub_emb,expand_eq_comp_X_pow,add_comp,X_comp,C_comp];rfl
  rw [S] at h
  let P := X+C a-(X^3+C a)^2
  obtain ⟨V,_,ev⟩ := clear v _ (1-X) P n d (by rw [h]; simp [P,rf]; ring)
  have dp : P.natDegree = 6 := by
    unfold P
    have a1 : (X+C a).natDegree = 1 := natDegree_X_add_C a
    have a3 : (X^3+C a).natDegree = 3 := by
      rw [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [a1,natDegree_pow,a3];decide),natDegree_pow,a3]
  have hv : ((1-X)*V).natDegree ≤ (1-X:K[X]).natDegree + V.natDegree := natDegree_mul_le
  have ht : (V.comp (X^3)).natDegree = V.natDegree * (X^3:K[X]).natDegree := natDegree_comp
  rw [natDegree_X_pow] at ht
  rw [← ev] at dp
  by_cases small : V.natDegree = 0
  · have c := natDegree_sub_le (V.comp (X^3)) ((1-X)*V)
    have b : ((1-X)*(V.comp (X^3)-(1-X)*V)).natDegree ≤ (1-X:K[X]).natDegree + (V.comp (X^3)-(1-X)*V).natDegree := natDegree_mul_le
    omega
  have nz : V.comp (X^3)-(1-X)*V ≠ 0 := by intro e; rw [e,mul_zero,natDegree_zero] at dp;omega
  have lt : ((1-X)*V).natDegree < (V.comp (X^3)).natDegree := by omega
  rw [natDegree_mul n nz,natDegree_sub_eq_left_of_natDegree_lt lt] at dp
  have dn : (1-X:K[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp),natDegree_X]
  omega
end II218
