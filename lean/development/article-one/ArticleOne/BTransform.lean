import ArticleOne.BOrderIdeal
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {I : Type} {h d T : ℕ}

theorem bind_degree {J : Type} (P : Poly I) (f : I → Poly J)
    (b : ∀ i, (f i).totalDegree ≤ 1) : (bind₁ f P).totalDegree ≤ P.totalDegree := by
  have E := congrArg (bind₁ f) P.as_sum
  rw [map_sum] at E
  rw [E]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (s i) (b i)).trans (Nat.mul_one _).le)

theorem move_injective (u : I → PowerSeries K) : Function.Injective (move u) := by
  have left : Function.LeftInverse (move (-u)) (move u) := by
    intro P
    unfold move
    rw [bind₁_bind₁]
    simp [bind₁_X_left]
  exact left.injective

theorem short_append {P : Poly I} (p : Short h P) {A : PowerSeries K}
    (l : Low T A) (d : ℕ) : Short (h+d*T) (C (A^d) * P) := by
  have pow (r : ℕ) : Low (r*T) (A^r) := by
    induction r with
    | zero =>
      intro n hn
      rw [pow_zero,PowerSeries.coeff_one,ite_eq_right (by omega)]
    | succ r ih =>
      rw [pow_succ,Nat.succ_mul]
      exact ih.mul l
  exact p.scalar (pow d)

def act (z : K) (u : I → PowerSeries K) (T d : ℕ) (P : Poly I) : Poly I :=
  C ((1-PowerSeries.X^T : PowerSeries K)^d) * move u (MvPolynomial.map (PowerSeries.rescale z) P)

theorem scale_inj {z : K} (nz : z ≠ 0) : Function.Injective (PowerSeries.rescale z) := by
  intro x y e
  apply PowerSeries.ext
  intro n
  have h := congrArg (PowerSeries.coeff n) e
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_rescale] at h
  exact mul_left_cancel₀ (pow_ne_zero _ nz) h

theorem act_ne {z : K} (nz : z ≠ 0) (u : I → PowerSeries K) (p : 0 < T)
    (d : ℕ) {P : Poly I} (ne : P ≠ 0) : act z u T d P ≠ 0 := by
  unfold act
  apply mul_ne_zero
  · exact ((C_injective _ _).ne (clear_ne p d)).trans_eq (map_zero _)
  apply (move_injective u).ne
    ((MvPolynomial.map_injective _ (scale_inj nz)).ne ne |>.trans_eq (map_zero _)) |>.trans_eq
  exact map_zero _

theorem act_bounds (z : K) (u : I → PowerSeries K)
    (L : ∀ i, Low T (u i * (1-PowerSeries.X^T)))
    {P : Poly I} (p : Short h P) (b : P.totalDegree ≤ d) :
    Short (h+d*T) (act z u T d P) ∧ (act z u T d P).totalDegree ≤ d := by
  let Q := MvPolynomial.map (PowerSeries.rescale z) P
  have l : Short h Q := by
    intro m n hn
    unfold Q
    rw [coeff_map,PowerSeries.coeff_rescale,p m n hn,mul_zero]
  have deg : Q.totalDegree ≤ d := by
    apply Finset.sup_le
    intro s hs
    apply le_trans _ b
    apply le_totalDegree (s := s)
    apply mem_support_iff.mpr
    intro e
    apply mem_support_iff.mp hs
    unfold Q
    rw [coeff_map,e,map_zero]
  let A : PowerSeries K := 1-PowerSeries.X^T
  constructor
  · have H := cleared u A low_factor (fun i => by rw [mul_comm]; exact L i) Q l
    have H' := short_append (T := T) H low_factor (d-Q.totalDegree)
    rw [add_assoc,← Nat.add_mul,Nat.add_sub_of_le deg,← mul_assoc,← map_mul] at H'
    change Short _ (C (A^(d-Q.totalDegree)*A^Q.totalDegree) * _) at H'
    rw [← pow_add,Nat.sub_add_cancel deg] at H'
    exact H'
  unfold act
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply le_trans _ deg
  apply bind_degree
  intro i
  exact (totalDegree_add _ _).trans (by rw [totalDegree_X,totalDegree_C]; decide)

theorem act_eval (z : K) (u x y : I → PowerSeries K)
    (E : ∀ i, u i + y i = PowerSeries.rescale z (x i)) (T d : ℕ) (P : Poly I) :
    eval y (act z u T d P) =
      (1-PowerSeries.X^T)^d * PowerSeries.rescale z (eval x P) := by
  rw [act,map_mul,eval_C,move_eval,show (fun i => u i+y i) = _ from funext E]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp [hp]
end I6B
