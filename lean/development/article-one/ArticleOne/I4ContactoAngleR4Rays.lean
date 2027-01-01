import ArticleOne.I4ContactoAngleRayscaleBudget
import ArticleOne.I4ContactoAngleMultiplierBudget
import ArticleOne.I4ContactoAngleSignedFrequency
open ArticleI ArticleI.Manuscript Real Finset Filter
open scoped Classical
namespace I4Contacto.Angles
noncomputable section

def rayScales (ι : Type) [Fintype ι] : Finset ℕ :=
  range (1+2*∑ I ∈ (univ : Finset ι).powerset, I.card)

theorem r4RayMultipliers {S : Alphabet} {ι α : Type} [Fintype ι]
    (hs : PrimeSet S) (arith : RationalPadicSubspaceTheorem)
    (base : ι → Expn S) (distinct : Function.Injective base)
    (pos : ∀ i, 1 < index S (base i)) (primitive : ∀ i, PrimitiveRay (base i))
    {d : ℕ} (pd : 4 ≤ d) :
    let f := Fintype.card ι
    let A := 2*d+3
    ∃ (E : ℕ → ℕ) (C : ℕ), E 0 = 0 ∧ rayDetExponent f ((rayScales ι).sup E) A+A+10 < C ∧
      ∀ᶠ M : ℕ in atTop, ∀ (angles : Finset α) (θ : α → ℝ) {X : ℝ},
      angles.Nonempty → 1 ≤ X →
      (∀ a ∈ angles, admissible (M^(3*C)) (1/(M:ℝ)^(40*C)) (θ a)) →
      ∃ j ∈ rayScales ι, angles.card < 2*(angles.filter fun a =>
        let R (i : ι) := rayPower (index S (base i)) (X*M^E j)
        let B := rayErrorExponent C (rayDetExponent f ((rayScales ι).sup E) A)
        signedNonresonance R (M^A) (1/(M:ℝ)^B) (θ a) ∧
        ∃ l : ℕ, 0 < l ∧ l ≤ M^(B+2*d*f+40) ∧
          (∀ i, near ((l:ℝ)*θ a) (R i) (1/(M:ℝ)^d)) ∧
          admissible (M^3) (1/(M:ℝ)^40) ((l:ℝ)*θ a)).card := by
  intro f A
  let J := rayScales ι
  let ν := A*(f+1)*(f+1).factorial
  let L := ∑ i, log (index S (base i))
  have pA : 0 < A := by dsimp [A]; omega
  have pν : (0:ℝ) < (ν:ℝ) := by
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos pA (Nat.succ_pos f)) (Nat.factorial_pos _))
  have pL : 0 ≤ L := sum_nonneg fun _ _ => log_natCast_nonneg _
  have bL (i : ι) : log (index S (base i)) ≤ L :=
    single_le_sum (fun j _ => log_natCast_nonneg (index S (base j))) (mem_univ i)
  obtain ⟨Δ,pΔ,gap⟩ := uniformProfileGap (rayProfile base) (primitiveProfiles hs base distinct pos primitive)
  have gaps (I : Finset ι) (i j : Option ↥I) (ne : i ≠ j) :
      ∃ p, Δ ≤ |rayProfile (fun i : ↥I => base i.val) i p -
        rayProfile (fun i : ↥I => base i.val) j p| := by
    have ne' : Option.map Subtype.val i ≠ Option.map Subtype.val j := by
      intro h
      apply ne
      cases i with
      | none =>
        cases j with
        | none => rfl
        | some j => cases h
      | some i =>
        cases j with
        | none => cases h
        | some j => exact congrArg some (Subtype.ext (Option.some.inj h))
    obtain ⟨p,h⟩ := gap _ _ ne'
    exact ⟨p,by cases i <;> cases j <;> exact h⟩
  obtain ⟨E,e₀,quotient⟩ := rayQuotientCommon (α:=α) hs arith (univ : Finset ι) base
    (fun i _ => pos i) pL (Nat.cast_nonneg A) pν pΔ (fun i _ => bL i) (fun I _ => gaps I)
  let N := J.sup E
  let U := rayDetExponent f N A
  let C := U+A+11
  let B := rayErrorExponent C U
  have cr : U < C := by dsimp [C];omega
  refine ⟨E,C,e₀,by dsimp [C,U,N,J];omega,?_⟩
  have Mbig := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually quotient
  have logBig := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
  have baseBig : ∀ᶠ M : ℕ in atTop, ∀ i, index S (base i) ≤ M :=
    eventually_all.mpr fun i => eventually_ge_atTop (index S (base i))
  filter_upwards [Mbig,logBig,baseBig,eventually_ge_atTop (f+2),
    eventually_ge_atTop ((f+1).factorial),eventually_gt_atTop (13*(f+2)^f)] with M regular logM bases mf fac big
  intro angles θ X non pX adm
  have hM : 2 ≤ M := by omega
  have cp : 0 < M^A := Nat.pow_pos (by omega)
  have qp : 0 < M^(N+1) := Nat.pow_pos (by omega)
  have freq : f+2 ≤ M^3 :=
    mf.trans (by have u := Nat.pow_le_pow_right (by omega : 0 < M) (show 1 ≤ 3 by decide); simpa using u)
  have cardJ : 2*(∑ I ∈ (univ : Finset ι).powerset, I.card) < J.card := by
    simp [J,rayScales]
  have entry (j : ℕ) (hj : j ∈ J) (i : ι) :
      (index S (base i):ℝ)*(M:ℝ)^E j ≤ (M^(N+1):ℕ) := by
    have le := le_sup (f:=E) hj
    exact_mod_cast ((Nat.mul_le_mul (bases i) (Nat.pow_le_pow_right (by omega) le)).trans_eq (by rw [pow_succ']))
  have size (I : Finset ι) :
      let n := Fintype.card (Option ↥I)
      let k := Fintype.card (Equiv.Perm (Option ↥I))
      (((M^A)^n)^k:ℕ) ≤ (M:ℝ)^(ν:ℝ) ∧
        k*(M^A*M^(N+1))^n ≤ M^(3*C) ∧
        ((k*(M^A*M^(N+1))^n:ℕ):ℝ) ≤ (M:ℝ)^U ∧
        (I.card+1:ℝ)*((M:ℝ)^U*(1/(M:ℝ)^B)) ≤ 1/(M:ℝ)^(40*C) := by
    have n : Fintype.card (Option ↥I) ≤ f+1 := by
      simpa only [Fintype.card_option,Fintype.card_coe] using Nat.succ_le_succ (card_le_univ I)
    have k : Fintype.card (Equiv.Perm (Option ↥I)) ≤ (Fintype.card (Option ↥I)).factorial :=
      (Fintype.card_perm).le
    simpa only [rpow_natCast,Fintype.card_option,Fintype.card_coe,Nat.cast_succ,U,B,ν] using
      r4RayBudget (M:=M) hM (show f+1 ≤ M by omega) fac n k cr
  have cA : ((M^A:ℕ):ℝ) ≤ (M:ℝ)^(A:ℝ) := by rw [rpow_natCast,Nat.cast_pow]
  obtain ⟨j,hj,h⟩ := regular angles θ J non cardJ pX logM cp cA qp (show 0 ≤ (1/(M:ℝ)^B) by positivity)
    (fun j hj i _ => entry j hj i) adm (fun I _ => size I)
  refine ⟨j,hj,h.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  simp only [mem_filter] at ha
  obtain ⟨ha,ar⟩ := ha
  let R (i : ι) := rayPower (index S (base i)) (X*M^E j)
  have good : signedNonresonance R (M^A) (1/(M:ℝ)^B) (θ a) := by
    intro h c hh hb cb
    apply circleDistance_lt.mpr
    intro k
    exact signedFrequency R (fun I => ar I (mem_powerset.mpr (subset_univ _))) h c hh hb cb k
  exact mem_filter.mpr ⟨ha,good,multiplier R pd hM big freq (θ a) good⟩
