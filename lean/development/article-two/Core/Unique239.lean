import Core.Col237
noncomputable section
namespace II237
open II157 II234 II119 II106 PowerSeries Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {t : Data l q I G}
    {P Q D E : Polynomial (base l j)}
open II159 II107
theorem unique {hq : 2 ≤ q} {b : I} {g : G b}
    (Y Z : Rect P Q → PowerSeries (base l j)) (sy : col j P Q t b g hq Y)
    (sz : col j P Q t b g hq Z) : Y = Z := by
  let f := (base l j).subtype
  have E (a : Rect P Q) (n : ℕ) :
      coeff n (PowerSeries.map f (Y a)) = coeff n (PowerSeries.map f (Z a)) := by
    induction n using Nat.strong_induction_on generalizing a with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn,sy.1,sz.1]
      have x := sy.2 a
      have y := sz.2 a
      simp only [Function.comp_apply] at x y
      unfold f at *
      rw [x,y,map_add,map_add,map_sum,map_sum]
      congr 1
      apply sum_congr rfl
      intro u _
      rw [map_sum,map_sum]
      apply sum_congr rfl
      intro k _
      rw [coeff_mul,coeff_mul]
      apply sum_congr rfl
      intro r hr
      have h := mem_antidiagonal.mp hr
      have big := letter t b hq _ u.property
      have lt : r.2 / (q*u.val) < n :=
        lt_of_le_of_lt (Nat.div_le_div_right (show r.2 ≤ n by omega)) (Nat.div_lt_self (by omega) big)
      rw [coeff_expand,coeff_expand,ih _ lt]
  funext a
  ext1 n
  exact Subtype.ext (by simpa only [coeff_map,f,Subring.subtype_apply] using E a n)
def obs (m : ℕ) (hm : 0 < m) (k : ℕ) (y : PowerSeries (base l j)) :=
  expand m hm.ne' (diff k y)
theorem compareObs (p : P.Monic) (s : Q.Monic) (d : D.Monic) (e : E.Monic)
    (pd : P ∣ D) (qe : Q ∣ E) (p0 : 0 < P.natDegree) (q0 : 0 < Q.natDegree)
    (d0 : 0 < D.natDegree) (e0 : 0 < E.natDegree) {hq : 2 ≤ q} {b : I} {g : G b}
    (Y : Rect D E → PowerSeries (base l j)) (sol : col j D E t b g hq Y)
    (Z : Rect P Q → PowerSeries (base l j)) (sz : col j P Q t b g hq Z)
    (m : ℕ) (hm : 0 < m) (k : ℕ) (i : Rect P Q) :
    obs m hm k (Z i) = proj P Q D E (fun a => obs m hm k (Y a)) i := by
  rw [unique Z _ sz (compatible p s d e pd qe p0 q0 d0 e0 Y sol)]
  have step : diff k (proj P Q D E Y i) = proj P Q D E (fun a => diff k (Y a)) i := by
    ext1 n
    simp only [proj,coeff_diff,map_sum,coeff_C_mul,mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  unfold obs
  rw [step]
  simp [proj,map_sum,expand_C]
end II237
