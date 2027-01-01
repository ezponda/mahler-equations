import ArticleOne.BFunction
import ArticleOne.I4BaseArticleR4
noncomputable section
namespace I6B
open ArticleI I4Base MvPolynomial
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {I : Type} [Fintype I]

def mass (P : MvPolynomial S K) := ∑ m ∈ P.support, ‖embed (P.coeff m)‖

theorem poly_bound (P : MvPolynomial S K) (l : P.totalDegree ≤ D)
    {n : ℕ} (p : 0 < n) :
    ‖embed (eval (fun g : S => (ν n g : K)) P)‖ ≤ mass P * (n : ℝ)^D := by
  rw [eval_eq,map_sum,mass,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [map_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [map_prod,norm_prod]
  calc
    _ ≤ ∏ i ∈ m.support, (n : ℝ) ^ m i := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast]
      exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (show ν n i ≤ n from (padicValNat_le_nat_log n).trans
          (Nat.log_le_self _ _))) _
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n from p)) ((le_totalDegree hm).trans l)

def Weight.massBound (a : Weight S M b D) := ∑ r, ∑ τ, mass (a.A r τ)

theorem Weight.growth (a : Weight S M b D) (n : ℕ) :
    ‖embed (a.seq n)‖ ≤ a.massBound * (n : ℝ)^D := by
  have pos (P : MvPolynomial S K) : 0 ≤ mass P :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases z : n = 0
  · have H : 0 ≤ a.massBound :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pos _
    rw [Weight.seq,ite_eq_left z,map_zero,norm_zero]
    positivity
  have bound (r τ) : mass (a.A r τ) ≤ a.massBound := by
    exact (Finset.single_le_sum (f := fun t => mass (a.A r t)) (fun _ _ => pos _)
      (Finset.mem_univ τ)).trans (Finset.single_le_sum (f := fun j => ∑ t, mass (a.A j t))
        (fun _ _ => Finset.sum_nonneg fun _ _ => pos _) (Finset.mem_univ r))
  rw [Weight.seq,ite_eq_right z]
  exact (poly_bound _ (a.bound _ _) (Nat.pos_of_ne_zero z)).trans
    (mul_le_mul_of_nonneg_right (bound _ _) (by positivity))

theorem Weight.converges (a : Weight S M b D) : Converges (PowerSeries.mk a.seq) := by
  intro z hz
  have h := (summable_pow_mul_geometric_of_norm_lt_one D
    (show ‖‖z‖‖ < 1 by simpa using hz)).mul_left a.massBound
  apply Summable.of_norm_bounded h
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _),term,PowerSeries.coeff_mk,norm_mul,norm_pow,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a.growth n) (by positivity)

theorem functional (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b) :
    FunctionalRelations (series a) := by
  obtain ⟨J,inst,⟨B⟩⟩ := Disc.articlePresentation (series a) (fun i => (a i).converges)
  have ind : Independent fun j => (a (B.a j)).seq := by
    intro c p
    apply Fintype.linearIndependent_iff.mp B.independent c
    exact (class_zero (a ∘ B.a) hs hm hb c).mpr p
  have ai : AlgebraicIndependent (Polynomial K) (series a ∘ B.a) :=
    algebraicIndependent_iff_injective_aeval.mpr (eval_inj (a ∘ B.a) hs hm hb ind)
  refine ⟨J,inst,B,Functional.classKernel embed B,?_⟩
  intro L field alg
  exact ⟨B.rationalRank (L := L) ai,Functional.rationalIdeal (K := K) (L := L) embed B ai⟩
end I6B
