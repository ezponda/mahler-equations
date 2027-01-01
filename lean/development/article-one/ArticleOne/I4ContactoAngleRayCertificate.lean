import ArticleOne.I4ContactoAngleRegular
import ArticleOne.I4ContactoAngleQuotientCap
open ArticleI ArticleI.Manuscript Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles

lemma indexSmooth {S : Alphabet} (hs : PrimeSet S) (a : Expn S) :
    (index S a).primeFactors ⊆ S := by
  refine smoothProduct univ (fun i : S => i.val^a i)
    (fun i => pow_pos (hs _ i.property).pos _) ?_
  intro i p hp
  obtain ⟨prime,divides,_⟩ := Nat.mem_primeFactors.mp hp
  have eq := (Nat.prime_dvd_prime_iff_eq prime (hs _ i.property)).mp
    (prime.dvd_of_dvd_pow divides)
  rw [eq]
  exact i.property

theorem rayQuotientRegular {S : Alphabet} {ι : Type} (hs : PrimeSet S)
    (arith : RationalPadicSubspaceTheorem) (I : Finset ι) (base : ι → Expn S)
    (basePos : ∀ i ∈ I, 1 < index S (base i))
    {L A ν Δ : ℝ} (pL : 0 ≤ L) (pA : 0 ≤ A) (pν : 0 < ν)
    (bL : ∀ i ∈ I, log (index S (base i)) ≤ L)
    (distinct : ∀ i j : Option ↥I, i ≠ j →
      ∃ p, Δ ≤ |rayProfile (fun i : ↥I => base i.val) i p -
        rayProfile (fun i : ↥I => base i.val) j p|)
    (E : ℕ → ℕ)
    (schedule : ∀ j > 0, 2*(∑ k ∈ range j, (E k:ℝ))+
       (2*Fintype.card (Option ↥I)*L+Fintype.card (Option ↥I)*A+ν+1) < (E j:ℝ)*Δ) :
    ∀ᶠ M : ℝ in atTop, ∀ (J : Finset ℕ) {X : ℝ} {C R H : ℕ} {B : ℝ},
      1 ≤ X → 1 ≤ log M → 0 < C → (C:ℝ) ≤ M^A → 0 < R →
      (∀ j ∈ J, ∀ i ∈ I, (index S (base i):ℝ)*M^E j ≤ (R:ℝ)) →
      let n := Fintype.card (Option ↥I)
      let k := Fintype.card (Equiv.Perm (Option ↥I))
      ((C^n)^k:ℕ) ≤ M^ν → k*(C*R)^n ≤ H → ((k*(C*R)^n:ℕ):ℝ) ≤ B →
      regularRows J I (rayRow I (rayQuotient base X M E) C) H B := by
  filter_upwards [rayRegular (σ:=ℕ) hs arith I pν, eventually_gt_atTop (1:ℝ)] with M regular m
  intro J X C R H B pX pM pC cap pR size n k mass det minor
  have data (j : ℕ) (hj : j ∈ J) (i : ι) (hi : i ∈ I) :
      0 < rayQuotient base X M E j i ∧ rayQuotient base X M E j i ≤ R ∧
        (rayQuotient base X M E j i).primeFactors ⊆ S := by
    have le := (quotientUpper hs (base i) (basePos i hi) pX m.le (E j)).trans (size j hj i hi)
    exact ⟨indexPos hs _,Nat.cast_le.mp le,indexSmooth hs _⟩
  refine regular J (rayQuotient base X M E) C R H B pC pR data mass det minor ?_
  intro e T rows
  let level : Option ↥I ↪ ℕ := e.trans ⟨Subtype.val,Subtype.val_injective⟩
  exact raySeparatedOfSchedule hs I (fun i => base i.val) (fun i => basePos i i.property)
    pL pA pν (fun i => bL i i.property) distinct E schedule pX (by linarith) pM pC cap
    level T rows
