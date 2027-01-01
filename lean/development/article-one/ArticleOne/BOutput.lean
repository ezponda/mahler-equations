import ArticleOne.BBoxes
noncomputable section
namespace I6B
open ArticleI MvPolynomial Elim
open scoped Classical
variable {T : Type} {k d H B e : ℕ}

theorem output_read {m : ℕ} (_hm : 0 < m) (P Q : MvPolynomial (Fin k) (Polynomial K))
    (p : P.totalDegree ≤ d) (q : Q.totalDegree ≤ d)
    (hp : ∀ s, (P.coeff s).natDegree < m) (hq : ∀ s, (Q.coeff s).natDegree < m)
    (eq : ∀ i : Fin m, ∀ s : Mon k d,
      (P.coeff (expVec s)).coeff i.val = (Q.coeff (expVec s)).coeff i.val) : P = Q := by
  apply MvPolynomial.ext
  intro s
  apply Polynomial.ext
  intro n
  by_cases hn : n < m
  · by_cases hs : s.degree ≤ d
    · have h : wt (fun i => s i) ≤ d := by
        change ∑ i, s i ≤ d
        change s.sum (fun _ x => x) ≤ d at hs
        rwa [Finsupp.sum_fintype _ _ (by simp)] at hs
      have E : expVec (toMon _ h) = s := Finsupp.ext (toMon_apply _ h)
      simpa only [E] using eq ⟨n,hn⟩ (toMon _ h)
    have Z (R : MvPolynomial (Fin k) (Polynomial K)) (l : R.totalDegree ≤ d) :
        R.coeff s = 0 := by
      by_contra ne
      exact hs ((le_totalDegree (mem_support_iff.mpr ne)).trans l)
    rw [Z P p,Z Q q]
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hp s).trans_le (le_of_not_gt hn)),
    Polynomial.coeff_eq_zero_of_natDegree_lt ((hq s).trans_le (le_of_not_gt hn))]

theorem output_card [Fintype T] (m : T → ℕ) (hm : ∀ t, 0 < m t)
    (Y : Finset (T → MvPolynomial (Fin k) (Polynomial K)))
    (bounds : T → Finset K)
    (deg : ∀ y ∈ Y, ∀ t, (y t).totalDegree ≤ d)
    (short : ∀ y ∈ Y, ∀ t s, ((y t).coeff s).natDegree < m t)
    (h : ∀ y ∈ Y, ∀ t s n, ((y t).coeff s).coeff n ∈ bounds t) :
    Y.card ≤ ∏ t, (bounds t).card^(m t*(d+k).choose k) := by
  let f : ↥Y → ((t : T) → Fin (m t) × Mon k d → ↥(bounds t)) :=
    fun y t p => ⟨_,h y.val y.property t (expVec p.2) p.1.val⟩
  have inj : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    funext t
    apply output_read (hm t) _ _ (deg _ x.property t) (deg _ y.property t)
      (short _ x.property t) (short _ y.property t)
    intro i s
    exact congrArg Subtype.val (congrFun (congrFun eq t) (i,s))
  have E : ((Finset.univ : Finset (Option (Fin k))).finsuppAntidiag d).card = (d+k).choose k := by
    simpa only [Mon,Fintype.card_coe] using mon_card k d
  simpa only [Fintype.card_pi,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Finset.prod_const,Finset.card_univ,E,Fintype.card_coe] using Fintype.card_le_of_injective f inj
end I6B
