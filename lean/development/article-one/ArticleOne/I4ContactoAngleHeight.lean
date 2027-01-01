import ArticleOne.I4ContactoAngleLastRow
open ArticleI ArticleI.Manuscript Real Finset Matrix
open scoped Classical
namespace I4Contacto.Angles
variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : Alphabet}

lemma indexSum (t : Finset ι) (D : ι → Expn S) :
    index S (∑ i ∈ t, D i) = ∏ i ∈ t, index S (D i) := by
  induction t using Finset.induction_on with
  | empty => simp [index]
  | @insert i t hi ih => rw [sum_insert hi,indexAdd,ih,prod_insert hi]

theorem heightCoordinate (hs : PrimeSet S) (a b : Expn S) (p : S) :
    exp (|(a p:ℝ)-(b p:ℝ)| * log p.val) ≤ (bandRatioHeight (index S a) (index S b):ℝ) := by
  let e := ((a p:ℤ)-(b p:ℤ)).natAbs
  have eq : (e:ℝ) = |(a p:ℝ)-(b p:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub]
    simp
  rw [← eq,exp_nat_mul,exp_log (by exact_mod_cast (hs _ p.property).pos)]
  dsimp only [e]
  exact_mod_cast bandHeightPrimePower S hs a b p

theorem heightTerms (hs : PrimeSet S) (A : Matrix ι ι ℤ)
    (D : ι → ι → Expn S) (c : ι → ι → ℕ) {C : ℕ}
    (fact : ∀ i j, (A i j).natAbs = c i j*index S (D i j))
    (cp : ∀ i j, 0 < c i j) (cb : ∀ i j, c i j ≤ C)
    (u v : Equiv.Perm ι) (p : S) :
    exp (|(∑ i, (D i (u.symm i) p:ℝ)*log p.val) -
            ∑ i, (D i (v.symm i) p:ℝ)*log p.val|) ≤
      (C:ℝ)^Fintype.card ι * bandRatioHeight (signedTerm A u) (signedTerm A v) := by
  let d (s : Equiv.Perm ι) := ∑ i, D (s i) i
  let b (s : Equiv.Perm ι) := ∏ i, c (s i) i
  have val (s : Equiv.Perm ι) : (d s p:ℝ)*log p.val =
      ∑ i, (D i (s.symm i) p:ℝ)*log p.val := by
    rw [← Equiv.sum_comp s (fun i => (D i (s.symm i) p:ℝ)*log p.val)]
    simp only [Equiv.symm_apply_apply]
    rw [← sum_mul]
    congr 1
    unfold d
    simp [Finsupp.finsetSum_apply]
  have term (s : Equiv.Perm ι) : (signedTerm A s).natAbs = b s*index S (d s) := by
    rw [signedTerm,Int.natAbs_mul,Int.units_natAbs,one_mul]
    change Int.natAbsHom _ = _
    rw [map_prod]
    simp only [Int.natAbsHom_apply,fact,d,b,indexSum,prod_mul_distrib]
  have bp (s : Equiv.Perm ι) : 0 < b s := prod_pos fun i _ => cp _ _
  have bound (s : Equiv.Perm ι) : b s ≤ C^Fintype.card ι := by
    unfold b
    simpa using (prod_le_prod (s:=univ) (f:=fun i => c (s i) i) (g:=fun _ => C) (fun i _ => cb _ _))
  have h := windowHeightMultipliers _ _ _ _ (indexPos hs (d u)) (indexPos hs (d v)) (bp u) (bp v)
  have height : bandRatioHeight (index S (d u)) (index S (d v)) ≤
      C^Fintype.card ι*bandRatioHeight (signedTerm A u) (signedTerm A v) := by
    rw [← term,← term] at h
    exact h.trans (Nat.mul_le_mul_right _ (max_le (bound u) (bound v)))
  rw [← val,← val,← sub_mul,abs_mul,abs_of_nonneg (log_natCast_nonneg _)]
  exact (heightCoordinate hs _ _ p).trans (by exact_mod_cast height)
