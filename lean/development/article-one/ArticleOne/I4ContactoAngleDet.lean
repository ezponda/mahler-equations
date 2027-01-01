import ArticleOne.I4ContactoAngleRay
import ArticleOne.I4ContactoExclude
open Matrix ArticleI ArticleI.Manuscript Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def signedTerm (A : Matrix ι ι ℤ) (σ : Equiv.Perm ι) :=
  (Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i

lemma detSum (A : Matrix ι ι ℤ) : A.det = ∑ σ, signedTerm A σ := by
  simp [Matrix.det_apply',signedTerm]

lemma detCap (A : Matrix ι ι ℤ) {C : ℕ} (size : ∀ i j, (A i j).natAbs ≤ C) :
    A.det.natAbs ≤ Fintype.card (Equiv.Perm ι)*C^Fintype.card ι := by
  rw [detSum,← Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (σ : Equiv.Perm ι) : |signedTerm A σ| ≤ (C:ℤ)^Fintype.card ι := by
    rw [signedTerm,abs_mul,← Int.natCast_natAbs,Int.units_natAbs,Nat.cast_one,one_mul,
      Finset.abs_prod]
    have b := Finset.prod_le_prod₀ (s:=univ) (f:=fun i => |A (σ i) i|) (g:=fun _ => (C:ℤ))
      (fun i _ => abs_nonneg _) (fun i _ => by rw [← Int.natCast_natAbs];exact_mod_cast size _ _)
    simpa using b
  exact (sum_le_sum (fun i _ => h i)).trans (by simp)

lemma adjCap (A : Matrix ι ι ℤ) {C : ℕ} (p : 0 < C) (size : ∀ i j, (A i j).natAbs ≤ C)
    (i j : ι) : (A.adjugate i j).natAbs ≤ Fintype.card (Equiv.Perm ι)*C^Fintype.card ι := by
  rw [adjugate_apply]
  apply detCap
  intro u v
  by_cases e : u=j
  · subst u
    by_cases h : v=i
    · subst v;simpa using (show 1 ≤ C by omega)
    simp [Pi.single_eq_of_ne h]
  simpa [e] using size u v

theorem nonsingular {S : Alphabet} (hs : PrimeSet S) (arith : RationalPadicSubspaceTheorem)
    {ν : ℝ} (pos : 0 < ν) :
    ∀ᶠ M : ℝ in atTop, ∀ A : Matrix ι ι ℤ, (∀ i j, A i j ≠ 0) →
      ((∏ σ, outsideBandMass S (signedTerm A σ).natAbs:ℕ):ℝ) ≤ M^ν →
      (∀ σ τ, σ ≠ τ → M^(ν+1) < (bandRatioHeight (signedTerm A σ) (signedTerm A τ):ℝ)) →
      A.det ≠ 0 := by
  filter_upwards [windowUniformBlockRatios S (Fintype.card (Equiv.Perm ι))
    (fun n _ => primitiveBandFinitenessOfSubspace arith S hs n) ν 1 pos one_pos] with M ev
  intro A ne cost sep zero
  rw [detSum] at zero
  obtain ⟨B,h,tot,_⟩ := partitionZeroSum (signedTerm A) univ zero
  have m : (1 : Equiv.Perm ι) ∈ B.biUnion id := tot.symm ▸ mem_univ _
  obtain ⟨T,ht,t⟩ := mem_biUnion.mp m
  change (1 : Equiv.Perm ι) ∈ T at t
  have nz (σ) : signedTerm A σ ≠ 0 := mul_ne_zero (Units.ne_zero _)
    (prod_ne_zero_iff.mpr (fun i _ => ne _ _))
  have sub : ∏ σ ∈ T, outsideBandMass S (signedTerm A σ).natAbs ≤
      ∏ σ, outsideBandMass S (signedTerm A σ).natAbs :=
    prod_le_prod_of_subset_of_one_le₀ (subset_univ T) (fun _ _ => Nat.zero_le _)
      (fun _ _ _ => outsideBandMass_pos _ _)
  have bound := ev _ T (card_le_univ _) (fun σ _ => nz σ) (h T ht) ((Nat.cast_le.mpr sub).trans cost)
  have e : T = {1} := by
    ext σ
    rw [mem_singleton]
    exact ⟨fun u => Classical.byContradiction fun g => (sep σ _ g).not_ge (bound _ u _ t),fun g => g.symm ▸ t⟩
  have z := (h T ht).2.1
  rw [e,sum_singleton] at z
  exact nz _ z
