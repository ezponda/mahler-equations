import ArticleOne.I4ContactoAngleRayCertificate
open ArticleI ArticleI.Manuscript Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles

/-- A common schedule for all exact supports, including the empty support. -/
theorem commonExponents {ι : Type} (R : Finset ι) {L A ν Δ : ℝ}
    (pL : 0 ≤ L) (pA : 0 ≤ A) (pΔ : 0 < Δ) :
    ∃ E : ℕ → ℕ, E 0 = 0 ∧ ∀ I ∈ R.powerset, ∀ j > 0,
      2*(∑ k ∈ range j, (E k:ℝ))+
        (2*Fintype.card (Option ↥I)*L+Fintype.card (Option ↥I)*A+ν+1) < (E j:ℝ)*Δ := by
  let c := 2*(R.card+1:ℝ)*L+(R.card+1:ℝ)*A+ν+1
  let E := exponents Δ c
  refine ⟨E,by rw [show E 0=exponents Δ c 0 from rfl,exponents],?_⟩
  intro I hi j pj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pj.ne'
  have e := exponentGap (Δ:=Δ) (C:=c) pΔ k
  change 2*(∑ j : Fin (k+1), (E j:ℝ))+c < (E (k+1):ℝ)*Δ at e
  have q : 2*(∑ j ∈ range (k+1), (E j:ℝ))+c < (E (k+1):ℝ)*Δ := by
    simpa only [Fin.sum_univ_eq_sum_range (fun j => (E j:ℝ)) (k+1)] using e
  have n : (Fintype.card (Option ↥I):ℝ) ≤ R.card+1 := by
    have le := card_le_card (mem_powerset.mp hi)
    simpa only [Fintype.card_option, Fintype.card_coe, Nat.cast_add, Nat.cast_one] using
      add_le_add_left (Nat.cast_le.mpr le : (I.card:ℝ) ≤ R.card) 1
  refine lt_of_le_of_lt ?_ q
  unfold c
  nlinarith only [mul_le_mul_of_nonneg_right n pL,mul_le_mul_of_nonneg_right n pA]

theorem rayQuotientCommon {S : Alphabet} {ι α : Type} (hs : PrimeSet S)
    (arith : RationalPadicSubspaceTheorem) (R : Finset ι) (base : ι → Expn S)
    (basePos : ∀ i ∈ R, 1 < index S (base i))
    {L A ν Δ : ℝ} (pL : 0 ≤ L) (pA : 0 ≤ A) (pν : 0 < ν) (pΔ : 0 < Δ)
    (bL : ∀ i ∈ R, log (index S (base i)) ≤ L)
    (distinct : ∀ I ∈ R.powerset, ∀ i j : Option ↥I, i ≠ j →
      ∃ p, Δ ≤ |rayProfile (fun i : ↥I => base i.val) i p -
        rayProfile (fun i : ↥I => base i.val) j p|) :
    ∃ E : ℕ → ℕ, E 0 = 0 ∧ ∀ᶠ M : ℝ in atTop,
      ∀ (angles : Finset α) (θ : α → ℝ) (J : Finset ℕ) {X : ℝ} {C Q H : ℕ}
        {B ε δ : ℝ},
      angles.Nonempty → 2*(∑ I ∈ R.powerset, I.card) < J.card →
      1 ≤ X → 1 ≤ log M → 0 < C → (C:ℝ) ≤ M^A → 0 < Q → 0 ≤ δ →
      (∀ j ∈ J, ∀ i ∈ R, (index S (base i):ℝ)*M^E j ≤ (Q:ℝ)) →
      (∀ a ∈ angles, admissible H ε (θ a)) →
      (∀ I ∈ R.powerset,
        let n := Fintype.card (Option ↥I)
        let k := Fintype.card (Equiv.Perm (Option ↥I))
        ((C^n)^k:ℕ) ≤ M^ν ∧ k*(C*Q)^n ≤ H ∧ ((k*(C*Q)^n:ℕ):ℝ) ≤ B ∧
          (I.card+1:ℝ)*(B*δ) ≤ ε) →
      ∃ j ∈ J, angles.card < 2*(angles.filter fun a =>
        ∀ I ∈ R.powerset, ∀ c : Option ↥I → ℤ, (∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ C) →
          ∀ k : ℤ, δ < |θ a*((c none:ℝ)+∑ i : ↥I,
            (c (some i):ℝ)*rayPower (index S (base i.val)) (X*M^E j))-k|).card := by
  obtain ⟨E,e₀,schedule⟩ := commonExponents R (ν:=ν) pL pA pΔ
  refine ⟨E,e₀,?_⟩
  have regular (I : ↥R.powerset) :=
    rayQuotientRegular hs arith I.val base
      (fun i hi => basePos i ((mem_powerset.mp I.property) hi)) pL pA pν
      (fun i hi => bL i ((mem_powerset.mp I.property) hi)) (distinct I.val I.property)
      E (schedule I.val I.property)
  filter_upwards [eventually_all.mpr regular, eventually_gt_atTop (1:ℝ)] with M all m
  intro angles θ J X C Q H B ε δ non many pX pM pC cap pQ pd size adm budget
  let D := rayQuotient base X M E
  let V (i : ι) := rayPower (index S (base i)) X
  have reg (I) (hi : I ∈ R.powerset) : regularRows J I (rayRow I D C) H B := by
    obtain ⟨mass,det,minor,_⟩ := budget I hi
    exact all ⟨I,hi⟩ J pX pM pC cap pQ
      (fun j hj i hi' => size j hj i (mem_powerset.mp hi hi')) mass det minor
  obtain ⟨j,hj,h⟩ := commonRay angles J R (fun I => rayRow I D C)
    (fun a I => rayVector (θ a) V I) non many (fun a ha _ _ => adm a ha) pd
    (fun I hi => (budget I hi).2.2.2) reg
  refine ⟨j,hj,h.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  simp only [mem_filter] at ha
  obtain ⟨ha,fail⟩ := ha
  refine mem_filter.mpr ⟨ha,fun I hi c hc k => ?_⟩
  apply rayTest hj (fail I hi) (fun i => rayPower (index S (base i)) (X*M^E j)) ?_ c hc k
  intro i hi'
  exact (quotientFormula (base i) (basePos i (mem_powerset.mp hi hi'))
    (zero_lt_one.trans_le pX) m.le (E j)).symm
