import ArticleOne.I4ContactoZero
open Polynomial
noncomputable section
namespace I4Contacto
variable {K : Type*} [Field K] {ι τ : Type*} [Fintype ι] [Fintype τ]

lemma compNZ {s : ℕ} (hs : 0 < s) {Q : K[X]} (hq : Q ≠ 0) : Q.comp (X^s) ≠ 0 := by
  intro e
  have t := congrArg natDegree e
  rw [natDegree_comp,natDegree_X_pow,natDegree_zero] at t
  have d := (mul_eq_zero.mp t).resolve_right hs.ne'
  rw [eq_C_of_natDegree_eq_zero d, C_comp] at e
  exact hq ((eq_C_of_natDegree_eq_zero d).trans e)

lemma pullCommon {s : ℕ} (hs : 0 < s) (P Q : τ → K[X])
    (D : K[X]) (hd : D ≠ 0) (divs : ∀ t, Q t ∣ D) :
    ∃ N : K[X], ∑ t, pull s (P t) (Q t) = pull s N D := by
  choose B b using divs
  refine ⟨∑ t, P t * B t, ?_⟩
  unfold pull
  rw [sum_comp, map_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  have hn := right_ne_zero_of_mul (b t ▸ hd : Q t * B t ≠ 0)
  rw [b t,mul_comp,mul_comp,map_mul,map_mul,
      mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero (compNZ hs hn))]

theorem pullRows [CharZero K] [IsAlgClosed K] {s : ℕ} (hs : 0 < s) {w : K} (hw : w ≠ 0)
    (A : ι → K[X]) (width : ∀ i, (A i).natDegree < s) (k : ℕ)
    (d : ι → τ → ℕ) (P Q : ι → τ → K[X]) (hq : ∀ i t, Q i t ≠ 0)
    (test : ∀ i t, s ∣ d i t ∨ ∀ a : K, a^s = w → (Q i t).eval (a^(d i t)) ≠ 0)
    (h : ∀ a : K, a^s = w → Reg a (∑ i, emb (A i) * ∑ t, pull (d i t) (P i t) (Q i t))) :
    ∀ a : K, a^s = w → Reg a (∑ i, emb (row k A i) * ∑ t, pull (d i t) (P i t) (Q i t)) := by
  classical
  have rep (i : ι) (t : τ) : ∃ U V : K[X], V ≠ 0 ∧ ∀ a : K, a^s = w →
      Reg a (pull (d i t) (P i t) (Q i t) - pull s U V) := by
    rcases test i t with ⟨b,hb⟩ | reg
    · by_cases bz : b = 0
      · subst b
        rw [mul_zero] at hb
        refine ⟨0,1,one_ne_zero,?_⟩
        intro a _
        rw [hb]
        unfold pull
        rw [pow_zero,comp_one,comp_one]
        apply Reg.sub
        · by_cases z : (Q i t).eval 1 = 0
          · simp [z,Reg]
          · apply ofDvd (RatFunc.denom_div_dvd _ _)
            rwa [eval_C]
        · apply ofDvd (RatFunc.denom_div_dvd _ _)
          simp
      refine ⟨(P i t).comp (X^b),(Q i t).comp (X^b),compNZ (Nat.pos_of_ne_zero bz) (hq i t),?_⟩
      intro a _
      simp [pull,hb,comp_assoc,pow_comp,pow_mul,Reg]
    · refine ⟨0,1,one_ne_zero,?_⟩
      intro a ha
      simp only [pull,zero_comp,map_zero,zero_div,sub_zero]
      apply ofDvd (RatFunc.denom_div_dvd _ _)
      rw [eval_comp,eval_pow,eval_X]
      exact reg a ha
  choose U V hv r using rep
  let D := ∏ i, ∏ t, V i t
  have hd : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    Finset.prod_ne_zero_iff.mpr fun t _ => hv i t
  have dv (i : ι) (t : τ) : V i t ∣ D :=
    (Finset.dvd_prod_of_mem (V i) (Finset.mem_univ t)).trans
      (Finset.dvd_prod_of_mem (fun j => ∏ l, V j l) (Finset.mem_univ i))
  choose N e using fun i => pullCommon hs (U i) (V i) D hd (dv i)
  apply totalRows hs hw A width k _ N D hd _ h
  intro a ha i
  change Reg a (_ - pull s (N i) D)
  rw [← e i, ← Finset.sum_sub_distrib]
  exact regSum _ fun t => r i t a ha
