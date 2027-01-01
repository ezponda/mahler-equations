import Core.Box172
noncomputable section
namespace II172
open Polynomial Finset II131 II106
open scoped Classical
variable {K : Type} [Field K] [IsAlgClosed K] {p q d r : ℕ} [hp : Fact p.Prime] [CharP K p]
    {J : Type} [Fintype J] {A B : K[X]}

omit [CharP K p] hp in
theorem polynomial (hq : 0 < q) (hp : 1 < p) (hb : B ≠ 0)
    (small : ∀ x : K, x ≠ 0 → B.rootMultiplicity x < p-1)
    (f : RatFunc K) (h0 : f.denom.eval 0 ≠ 0) {g : K[X]}
    (e : f - rf A*sig q f - rf B*(sig q f)^p = rf g) : f = rf f.num := by
  let D := f.denom
  let N := f.num
  have dn : D ≠ 0 := f.denom_ne_zero
  suffices D.natDegree = 0 by
    have H : D = 1 := by rw [eq_C_of_natDegree_eq_zero this,← this,coeff_natDegree,
      show D.leadingCoeff = 1 from f.monic_denom,map_one]
    conv_lhs => rw [← f.num_div_denom]
    rw [show f.denom = 1 from H,map_one,div_one];rfl
  by_contra hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root D (by rw [degree_eq_natDegree dn];exact_mod_cast hd)
  obtain ⟨y,hy,maxi⟩ := D.roots.toFinset.exists_max_image (fun x => D.rootMultiplicity x)
    ⟨z,Multiset.mem_toFinset.mpr ((mem_roots dn).mpr hz)⟩
  have yr := (mem_roots dn).mp (Multiset.mem_toFinset.mp hy)
  let s := D.rootMultiplicity y
  have sp : 0 < s := (rootMultiplicity_pos dn).mpr yr
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq y hq
  have xn : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hq.ne'] at hx
    rw [← hx] at yr
    exact h0 yr
  let t := D.rootMultiplicity x
  have ts : t ≤ s := by
    by_cases h : 0 < t
    · exact maxi x (Multiset.mem_toFinset.mpr ((mem_roots dn).mpr ((rootMultiplicity_pos dn).mp h)))
    exact (Nat.eq_zero_of_not_pos h).le.trans (Nat.zero_le _)
  let R := X - C x
  let F := N.comp (X^q)
  let G := D.comp (X^q)
  have gs : R^s ∣ G := by
    have a : R ∣ (X^q-C y) := dvd_iff_isRoot.mpr (by simp [IsRoot,hx])
    apply dvd_trans (pow_dvd_pow_of_dvd a s)
    obtain ⟨Z,h⟩ := pow_rootMultiplicity_dvd D y
    exact ⟨Z.comp (X^q),by unfold G;conv_lhs => rw [h,mul_comp,pow_comp,sub_comp,X_comp,C_comp]⟩
  have fe : F.eval x ≠ 0 := by
    have ne := aeval_ne_zero_of_isCoprime f.isCoprime_num_denom y
    change N.eval y ≠ 0 ∨ D.eval y ≠ 0 at ne
    rw [show F = N.comp (X^q) from rfl,eval_comp,eval_pow,eval_X,hx]
    exact ne.resolve_right (not_not.mpr yr)
  have gn : G ≠ 0 := ne_zero_of_natDegree_gt (by
    unfold G;rw [natDegree_comp,natDegree_X_pow];exact Nat.mul_pos (Nat.pos_of_ne_zero hd) hq)
  let ι := algebraMap K[X] (RatFunc K)
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have dg := (map_ne_zero_iff ι inj).mpr gn
  have dd := (map_ne_zero_iff ι inj).mpr dn
  have E : D * (B*F^p) = (N-g*D)*G^p - D*(A*F)*G^(p-1) := by
    change f - ι A*(ι F / ι G) - ι B*(ι F / ι G)^p = ι g at e
    rw [show f = ι N / ι D from f.num_div_denom.symm] at e
    apply inj
    simp only [map_mul,map_sub,map_pow]
    have a := congrArg (fun z => z * (ι D * (ι G)^p)) e
    rw [div_pow] at a
    have aux : ι A*(ι F / ι G)*(ι D * (ι G)^p) = ι D*(ι A*ι F)*(ι G)^(p-1) := by
      conv_lhs => rw [show p = p-1+1 by omega,pow_succ]
      field_simp
    rw [sub_mul,sub_mul,aux] at a
    field_simp at a
    linear_combination -a
  have div : R^(t+(p-1)) ∣ D * (B*F^p) := by
    rw [E]
    apply dvd_sub
    · apply dvd_mul_of_dvd_right
      apply dvd_trans _ (pow_dvd_pow_of_dvd gs p)
      rw [← pow_mul]
      apply pow_dvd_pow
      have hs := Nat.mul_le_mul_right (p-1) sp
      have eq : s*(p-1) + s = s*p := by rw [← Nat.mul_succ,show (p-1).succ = p by omega]
      nlinarith
    · rw [pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_rootMultiplicity_dvd D x) _)
        (pow_dvd_pow_of_dvd (dvd_trans (dvd_pow_self _ sp.ne') gs) _)
  have fn : F ≠ 0 := by rintro h;rw [h,eval_zero] at fe;contradiction
  have n := mul_ne_zero hb (pow_ne_zero p fn)
  have H := (le_rootMultiplicity_iff (mul_ne_zero dn n)).mpr div
  have Z : (F^p).rootMultiplicity x = 0 := Nat.eq_zero_of_not_pos (by
    rw [rootMultiplicity_pos (pow_ne_zero p fn),IsRoot,eval_pow];exact pow_ne_zero p fe)
  rw [rootMultiplicity_mul (mul_ne_zero dn n),rootMultiplicity_mul n,Z,add_zero] at H
  exact (small x xn).not_ge (Nat.le_of_add_le_add_left H)
end II172
