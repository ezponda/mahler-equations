import Core.Commute237
noncomputable section
namespace II237
open II157 II234 II119 II106 PowerSeries Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {t : Data l q I G}
    {P Q D E : Polynomial (base l j)}
def proj (P Q D E : Polynomial (base l j)) (Y : Rect D E → PowerSeries (base l j))
    (i : Rect P Q) := ∑ a, C (project P Q D E i a) * Y a
theorem compatible (p : P.Monic) (s : Q.Monic) (d : D.Monic) (e : E.Monic)
    (pd : P ∣ D) (qe : Q ∣ E) (p0 : 0 < P.natDegree) (q0 : 0 < Q.natDegree)
    (d0 : 0 < D.natDegree) (e0 : 0 < E.natDegree) {hq : 2 ≤ q} {b : I} {g : G b}
    (Y : Rect D E → PowerSeries (base l j)) (sol : col j D E t b g hq Y) :
    col j P Q t b g hq (proj P Q D E Y) := by
  let f := (base l j).subtype
  let M := fun (i : Rect P Q) (k : Rect D E) => C (f (project P Q D E i k))
  have eq (i : Rect P Q) : PowerSeries.map f (proj P Q D E Y i) =
      ∑ a, M i a * PowerSeries.map f (Y a) := by simp [proj,M]
  constructor
  · intro i
    simp [proj,map_sum,coeff_C_mul,sol.1]
  intro i
  simp only [Function.comp_apply]
  rw [eq]
  have step (a) := sol.2 a
  simp only [Function.comp_apply] at step
  unfold f at *
  conv_lhs => arg 2; ext a; rw [step a]
  conv_lhs => simp only [mul_add,mul_sum,sum_add_distrib]
  congr 1
  · rw [sum_eq_single_of_mem ((⟨0,d0⟩,⟨0,e0⟩) : Rect D E) (mem_univ _)]
    · by_cases hi : i.1.val = 0 <;> by_cases hj : i.2.val = 0 <;> simp [hi,hj,M,project,delta p _ 0 p0,delta s _ 0 q0,seedAt]
    intro a _ ne
    rw [if_neg (by
      intro h
      exact ne (Prod.ext (Fin.ext h.1) (Fin.ext h.2))),mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  simp only [eq,map_sum,map_mul,expand_C,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp only [← mul_assoc,← sum_mul]
  congr 1
  simp only [M,expand_C,baseEntry]
  exact branch p s d e pd qe _ _ _ _ _ _ _ _
end II237
