import Core.Const236
noncomputable section
namespace II237
open II157 II234 Polynomial Finset
variable {K : Type} [Field K] {R : Subring K}
theorem small {P : Polynomial R} (p : P.Monic) (F : Polynomial R) (i : Fin P.natDegree) :
    ((X*F) %ₘ P).coeff i.val = ∑ j, mulX P i j * (F %ₘ P).coeff j.val := by
  have E : modByMonicHom P (X * (F %ₘ P)) = modByMonicHom P (X * F) := by
    rw [← sub_eq_zero,← map_sub,← mul_sub]
    exact (modByMonic_eq_zero_iff_dvd p).mpr (dvd_mul_of_dvd_right (dvd_modByMonic_sub F P) _)
  change (modByMonicHom P (X*F)).coeff i.val = _
  rw [← E]
  by_cases z : F %ₘ P = 0
  · simp [z]
  have lt := degree_modByMonic_lt F p
  rw [degree_eq_natDegree p.ne_zero,degree_eq_natDegree z] at lt
  have deg : (F %ₘ P).natDegree < P.natDegree := by exact_mod_cast lt
  conv_lhs => rw [as_sum_range_C_mul_X_pow' (F %ₘ P) deg]
  simp only [← smul_eq_C_mul,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,finsetSum_coeff,coeff_smul,smul_eq_mul]
  unfold mulX
  simp only [mul_comm _ ((F %ₘ P).coeff _)]
  rw [Fin.sum_univ_eq_sum_range (fun j => (F %ₘ P).coeff j * ((X*X^j) %ₘ P).coeff i.val)]
  rfl
theorem commute {P D : Polynomial R} (p : P.Monic) (d : D.Monic) (pd : P ∣ D)
    (i : Fin P.natDegree) (k : Fin D.natDegree) :
    (∑ j : Fin D.natDegree, mat P i.val j.val * mulX D j k) =
    ∑ j : Fin P.natDegree, mulX P i j * mat P j.val k.val := by
  unfold mat
  rw [← small p (X^k.val) i, reduce p d pd]
  apply sum_congr rfl
  intro j _
  unfold mulX mat
  exact mul_comm _ _
theorem branch {P Q D E : Polynomial R} (p : P.Monic) (q : Q.Monic)
    (d : D.Monic) (e : E.Monic) (pd : P ∣ D) (qe : Q ∣ E)
    (A B H U : PowerSeries K) (l r : ℕ) (i : Rect P Q) (k : Rect D E) :
    (∑ j, PowerSeries.C (R.subtype (project P Q D E i j)) *
      entry D E R.subtype A B H U l r j k) =
    ∑ j, entry P Q R.subtype A B H U l r i j *
      PowerSeries.C (R.subtype (project P Q D E j k)) := by
  let f := (PowerSeries.C (R:=K)).comp R.subtype
  by_cases h : r = 1
  · simp only [entry,h,ite_true,mul_add,add_mul,sum_add_distrib,mul_ite,ite_mul,mul_zero,
      zero_mul,sum_ite_eq,sum_ite_eq',mem_univ]
    congr 1
    · ring
    simp only [Fintype.sum_prod_type,project,mul_ite,ite_mul,mul_zero,zero_mul,← ite_sum_zero,
      sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
    have eq := congrArg f (commute q e qe i.2 k.2)
    simp only [f,RingHom.comp_apply,map_sum,map_mul] at eq
    simp only [map_mul]
    have HH := congrArg (fun z => PowerSeries.C (R.subtype (mat P i.1.val k.1.val)) * H * z) eq
    simp only [mul_sum] at HH
    refine Eq.trans ?_ (HH.trans ?_) <;> apply sum_congr rfl <;> intros <;> ring
  by_cases g : r = l
  · have hl : l ≠ 1 := g ▸ h
    simp only [entry,h,g,hl,ite_false,ite_true,Fintype.sum_prod_type,project,mul_ite,ite_mul,
      mul_zero,zero_mul,sum_ite_eq,sum_ite_eq',mem_univ]
    have eq := congrArg f (commute p d pd i.1 k.1)
    simp only [f,RingHom.comp_apply,map_sum,map_mul] at eq
    simp only [map_mul]
    have HH := congrArg (fun z => PowerSeries.C (R.subtype (mat Q i.2.val k.2.val)) * B * z) eq
    simp only [mul_sum] at HH
    refine Eq.trans ?_ (HH.trans ?_) <;> apply sum_congr rfl <;> intros <;> ring
  simp [entry,h,g,mul_ite,ite_mul,mul_comm]
end II237
