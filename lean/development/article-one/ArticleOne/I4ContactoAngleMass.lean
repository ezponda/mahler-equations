import ArticleOne.I4ContactoAngleDet
open Matrix ArticleI ArticleI.Manuscript Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Alphabet} {C : ℕ}

lemma smoothProduct (t : Finset ι) (D : ι → ℕ) (p : ∀ i, 0 < D i)
    (sm : ∀ i, (D i).primeFactors ⊆ S) : (∏ i ∈ t, D i).primeFactors ⊆ S := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t h ih =>
    rw [prod_insert h,Nat.primeFactors_mul (p i).ne' (prod_pos (fun j _ => p j)).ne']
    exact union_subset (sm i) ih

theorem detMass (A : Matrix ι ι ℤ)
    (fact : ∀ i j, ∃ c D : ℕ, (A i j).natAbs = c*D ∧ 0 < c ∧ c ≤ C ∧
      0 < D ∧ D.primeFactors ⊆ S) :
    ∏ σ, outsideBandMass S (signedTerm A σ).natAbs ≤
      (C^Fintype.card ι)^Fintype.card (Equiv.Perm ι) := by
  choose c D e pc cap pd sm using fact
  have one (σ : Equiv.Perm ι) : outsideBandMass S (signedTerm A σ).natAbs ≤ C^Fintype.card ι := by
    have read : (signedTerm A σ).natAbs = (∏ i, c (σ i) i)*(∏ i, D (σ i) i) := by
      rw [signedTerm,Int.natAbs_mul,Int.units_natAbs,one_mul,← prod_mul_distrib]
      simp_rw [← e]
      exact map_prod Int.natAbsHom _ _
    have a := prod_pos (s:=univ) (f:=fun i => c (σ i) i) (fun i _ => pc _ _)
    have b := prod_pos (s:=univ) (f:=fun i => D (σ i) i) (fun i _ => pd _ _)
    rw [read,windowOutsideMassMultiply S a b (smoothProduct _ _ (fun i => pd _ _) (fun i => sm _ _))]
    refine (windowOutsideMassLe S a).trans ?_
    simpa using (Finset.prod_le_prod (s:=univ) (f:=fun i => c (σ i) i) (g:=fun _ => C) (fun i _ => cap _ _))
  simpa using (Finset.prod_le_prod (s:=univ) (f:=fun σ => outsideBandMass S (signedTerm A σ).natAbs)
    (g:=fun _ => C^Fintype.card ι) (fun σ _ => one σ))
