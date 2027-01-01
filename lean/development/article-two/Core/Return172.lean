import Core.Pole172
noncomputable section
namespace II172
open Polynomial Finset II131 II106
open scoped Classical
variable {K : Type} [Field K] [IsAlgClosed K] {p q d r : ℕ} [hp : Fact p.Prime] [CharP K p]
    {J : Type} [Fintype J] {A B : K[X]}

def keep (d b m : ℕ) :=
  Icc 1 d \ (Icc 1 ((d-b)/m)).image (fun j => b + m*j)

theorem fits {b m i : ℕ} (hm : 0 < m) (hi : 0 < i) :
    i ≤ (d-b)/m ↔ b + m*i ≤ d := by
  rw [Nat.le_div_iff_mul_le hm,mul_comm]
  have := Nat.mul_pos hm hi
  omega

theorem size (d b m : ℕ) (hm : 0 < m) : (keep d b m).card = d - (d-b)/m := by
  have sub : (Icc 1 ((d-b)/m)).image (fun j => b + m*j) ⊆ Icc 1 d := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨l,u⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.add_pos_right _ (Nat.mul_pos hm l),(fits hm l).mp u⟩
  rw [keep,card_sdiff_of_subset sub,card_image_of_injective _ (fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)),Nat.card_Icc,Nat.card_Icc]
  simp

set_option maxHeartbeats 1200000 in
omit [CharP K p] hp in
theorem lower (hb : B ≠ 0) (hq : 0 < q) (hp : 1 < p)
    (ha : A.natDegree < B.natDegree + q*(p-1))
    (small : ∀ x : K, x ≠ 0 → B.rootMultiplicity x < p-1) (d : ℕ) :
    passes p q A B (fun j : ↥(keep d B.natDegree (q*p)) => X^j.val) := by
  rintro c ⟨j,hj⟩ ⟨f,h0,hf,e⟩
  let S := keep d B.natDegree (q*p)
  let g := ∑ i : ↥S, C (c i)*X^i.val
  have R : f - rf A*sig q f - rf B*(sig q f)^p = rf g := by
    simpa only [g,rf,map_sum] using e
  have H := polynomial hq hp hb small f h0 R
  let F := f.num
  have E : op p q A B F = g := by
    have r : rf F - rf A*sig q (rf F) - rf B*(sig q (rf F))^p = rf g :=
      congrArg (fun z => z - rf A*sig q z - rf B*(sig q z)^p) H.symm |>.trans R
    apply (IsFractionRing.injective K[X] (RatFunc K))
    simpa [rf,sig,op] using r
  have nz : F ≠ 0 := by
    intro z
    have h := congrArg (fun P : K[X] => P.coeff j.val) E
    simp only [op,z,zero_comp,mul_zero,zero_pow (by omega : p ≠ 0),sub_zero,
      coeff_zero,g,finsetSum_coeff,coeff_C_mul_X_pow,Subtype.val_inj] at h
    exact hj (by simpa using h.symm)
  have pos : 0 < F.natDegree := by
    by_contra! h
    apply nz
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),coeff_zero_eq_eval_zero,
      show F.eval 0 = 0 from hf,map_zero]
  let n := B.natDegree + q*p*F.natDegree
  have deg : g.natDegree = n := by rw [← E];exact degOp hb hq hp ha pos
  have gn : g ≠ 0 := ne_zero_of_natDegree_gt (by rw [deg];exact (Nat.add_pos_right _ (Nat.mul_pos (Nat.mul_pos hq (by omega : 0 < p)) pos) : 0 < n))
  apply leadingCoeff_ne_zero.mpr gn
  rw [← coeff_natDegree,deg]
  unfold g
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_C_mul_X_pow]
  apply ite_eq_right
  intro eq
  obtain ⟨h,h'⟩ := mem_sdiff.mp i.property
  apply h'
  apply mem_image.mpr
  refine ⟨F.natDegree,mem_Icc.mpr ⟨pos,(fits (Nat.mul_pos hq (by omega : 0 < p)) pos).mpr ?_⟩,?_⟩
  · have := (mem_Icc.mp h).2
    unfold n at eq
    omega
  · first | exact eq.symm | exact eq

theorem prop25 (hb : B ≠ 0) (hq : 0 < q)
    (ha : A.natDegree < B.natDegree + q*(p-1))
    (small : ∀ x : K, x ≠ 0 → B.rootMultiplicity x < p-1) (d : ℕ) :
    let S := keep d B.natDegree (q*p)
    let r := (d-B.natDegree)/(q*p)
    S.card = d-r ∧
    (∀ i : ↥S, ((X : K[X])^i.val).eval 0 = 0 ∧ ((X : K[X])^i.val).natDegree ≤ d) ∧
    passes p q A B (fun i : ↥S => X^i.val) ∧
    ∀ (s : ℕ) (g : Fin s → K[X]), (∀ j, (g j).eval 0 = 0 ∧ (g j).natDegree ≤ d) →
      passes p q A B g → s ≤ d-r := by
  have hm := Nat.mul_pos hq hp.out.pos
  refine ⟨size _ _ _ hm,?_,lower hb hq hp.out.one_lt ha small d,?_⟩
  · intro i
    obtain ⟨l,u⟩ := mem_Icc.mp (mem_sdiff.mp i.property).1
    rw [eval_pow,eval_X,zero_pow (by omega : i.val ≠ 0),natDegree_X_pow]
    exact ⟨rfl,u⟩
  · intro s g hg pass
    have H := upper (r:=(d-B.natDegree)/(q*p)) hb hq ha g hg pass
      (fun i => (fits hm (Nat.succ_pos i.val)).mp i.isLt)
    rw [Fintype.card_fin] at H
    omega
end II172
