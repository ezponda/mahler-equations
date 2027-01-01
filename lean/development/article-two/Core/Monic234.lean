import Core.Project232
noncomputable section
namespace II234
open Polynomial Finset
variable {R : Type} [CommRing R] [Nontrivial R]
def mat (P : R[X]) (i j : ℕ) := ((X^j) %ₘ P).coeff i
theorem delta {P : R[X]} (p : P.Monic) (i j : ℕ) (hj : j < P.natDegree) :
    mat P i j = if i = j then 1 else 0 := by
  unfold mat
  rw [(modByMonic_eq_self_iff p).mpr (by rw [degree_X_pow,degree_eq_natDegree p.ne_zero]; exact_mod_cast hj),
    coeff_X_pow]
theorem reduce {P D : R[X]} (p : P.Monic) (d : D.Monic) (div : P ∣ D)
    (F : R[X]) (i : ℕ) :
    (F %ₘ P).coeff i = ∑ j : Fin D.natDegree, (F %ₘ D).coeff j.val * mat P i j.val := by
  have E : modByMonicHom P (F %ₘ D) = modByMonicHom P F := by
    rw [← sub_eq_zero,← map_sub]
    exact (modByMonic_eq_zero_iff_dvd p).mpr (div.trans (dvd_modByMonic_sub F D))
  change (modByMonicHom P F).coeff i = _
  rw [← E]
  by_cases z : F %ₘ D = 0
  · simp [← E,z]
  have lt := degree_modByMonic_lt F d
  rw [degree_eq_natDegree d.ne_zero,degree_eq_natDegree z] at lt
  have deg : (F %ₘ D).natDegree < D.natDegree := by exact_mod_cast lt
  conv_lhs => rw [as_sum_range_C_mul_X_pow' (F %ₘ D) deg]
  rw [Fin.sum_univ_eq_sum_range (fun j => (F %ₘ D).coeff j * mat P i j)]
  simp only [← smul_eq_C_mul,map_sum,map_smul,finsetSum_coeff,coeff_smul,smul_eq_mul]
  rfl
abbrev Box (P Q : R[X]) := Fin P.natDegree × Fin Q.natDegree
def project (P Q D E : R[X]) (i : Box P Q) (j : Box D E) :=
  mat P i.1.val j.1.val * mat Q i.2.val j.2.val
def term (P Q F G : R[X]) (i : Box P Q) :=
  (F %ₘ P).coeff i.1.val * (G %ₘ Q).coeff i.2.val
theorem tensor {P Q D E : R[X]} (p : P.Monic) (q : Q.Monic) (d : D.Monic) (e : E.Monic)
    (pd : P ∣ D) (qe : Q ∣ E) (F G : R[X]) (i : Box P Q) :
    term P Q F G i = ∑ j : Box D E, project P Q D E i j * term D E F G j := by
  unfold term
  rw [reduce p d pd,reduce q e qe,Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  unfold project
  dsimp
  ring
theorem minor {P Q D E : R[X]} (p : P.Monic) (q : Q.Monic)
    (v : P.natDegree ≤ D.natDegree) (w : Q.natDegree ≤ E.natDegree)
    (i j : Box P Q) :
    project P Q D E i (Fin.castLE v j.1,Fin.castLE w j.2) = if i = j then 1 else 0 := by
  classical
  simp only [project,Fin.coe_castLE,delta p _ _ j.1.isLt,delta q _ _ j.2.isLt]
  by_cases h : i.1.val = j.1.val <;> simp [h,Prod.ext_iff,Fin.ext_iff,ite_and]
def column (P Q : R[X]) (F : ℕ → R[X][X]) (i : Box P Q) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ a ∈ (F n).support, term P Q ((F n).coeff a) (X^a) i
theorem columns {P Q D E : R[X]} (p : P.Monic) (q : Q.Monic) (d : D.Monic) (e : E.Monic)
    (pd : P ∣ D) (qe : Q ∣ E) (F : ℕ → R[X][X]) (i : Box P Q) :
    column P Q F i = ∑ j : Box D E, PowerSeries.C (project P Q D E i j) * column D E F j := by
  ext n
  simp only [column,map_sum,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,Finset.mul_sum]
  rw [sum_comm (s := Finset.univ)]
  apply sum_congr rfl
  intro a _
  exact tensor p q d e pd qe _ _ _
end II234
