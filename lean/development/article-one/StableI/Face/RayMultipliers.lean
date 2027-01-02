import StableI.Face.RayDeterminant
import ArticleOne.I4ContactoAngleR4Rays

/-!
# The ray-multiplier interface and its two providers

The proof of Theorem 2.8 of an earlier edition of Article I (`face`) needs one arithmetic input
about the additional rays: a common scale at which most admissible angles avoid
every resonance with the rounded ray powers and admit a short multiplier (the
paragraph "One good scale per angle" of subsection `rayscale`). In the
historical project this input is `I4Contacto.Angles.r4RayMultipliers`, whose
proof passes the rational `p`-adic subspace theorem down to
`I4Contacto.Angles.nonsingular`, the only place where it is consumed.

`RayMultiplierSupply` is the statement of that input, with the scale exponents
`E` quantified existentially. It is the smallest interface at which the
printed elementary argument can replace the historical one: below it the
schedule `E` is fixed by the historical proof (`commonExponents`, which grows
from the bottom), while the elementary argument needs the top-heavy ordering of
the printed schedule `H_j = H_0 M^(F_{n_*} - F_j)`.

* `historicalRayMultipliers` derives the interface from the subspace theorem
  through the historical proof. It is kept as an alternative and is not used
  by the elementary chain.
* `elementaryRayMultipliers` proves it with the valuation-dominance argument of
  Lemma 7.4 (`rayminors`), without any subspace theorem.
-/

namespace StableI.Face

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Real Finset Filter
open scoped Classical

/-- The arithmetic input on additional rays used by the two-prime face theorem:
for distinct primitive bases, there are scale exponents `E` and a constant `C`
such that, for every large `M`, among any nonempty family of admissible angles
more than half avoid all signed resonances with the rounded ray powers at one
common scale `X M^(E j)` and admit a short multiplier `l`. This is exactly the
conclusion of `I4Contacto.Angles.r4RayMultipliers`. -/
def RayMultiplierSupply : Prop :=
  ∀ {S : Alphabet} {ι α : Type} [Fintype ι], PrimeSet S →
    ∀ (base : ι → Expn S), Function.Injective base →
    (∀ i, 1 < index S (base i)) → (∀ i, PrimitiveRay (base i)) →
    ∀ {d : ℕ}, 4 ≤ d →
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
          admissible (M^3) (1/(M:ℝ)^40) ((l:ℝ)*θ a)).card

/-- Use of the interface with the binders of `r4RayMultipliers`. -/
theorem RayMultiplierSupply.apply (ray : RayMultiplierSupply) {S : Alphabet} {ι α : Type}
    [Fintype ι] (hs : PrimeSet S) (base : ι → Expn S) (distinct : Function.Injective base)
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
          admissible (M^3) (1/(M:ℝ)^40) ((l:ℝ)*θ a)).card :=
  ray hs base distinct pos primitive pd

/-- The historical provider: the interface from the rational `p`-adic subspace
theorem, through `I4Contacto.Angles.r4RayMultipliers`. -/
theorem historicalRayMultipliers (arith : RationalPadicSubspaceTheorem) :
    RayMultiplierSupply :=
  fun hs base distinct pos primitive _ pd =>
    r4RayMultipliers hs arith base distinct pos primitive pd

/-- Elementary analogue of `I4Contacto.Angles.rayQuotientCommon`: the same
common-scale conclusion, for scales `J ⊆ [0, N]`, with a top-heavy schedule and
the coordinatewise gap instead of the subspace theorem. -/
theorem rayQuotientCommonElementary {S : Alphabet} {ι α : Type} (hs : PrimeSet S)
    (R : Finset ι) (base : ι → Expn S) (basePos : ∀ i ∈ R, 1 < index S (base i))
    {L A Δ : ℝ} (pL : 0 ≤ L) (pΔ : 0 < Δ)
    (bL : ∀ i ∈ R, log (index S (base i)) ≤ L)
    (gap : ∀ I ∈ R.powerset, ∀ i j : Option ↥I, i ≠ j → ∀ p : S,
      0 < rayProfile (fun i : ↥I => base i.val) i p →
      Δ ≤ |rayProfile (fun i : ↥I => base i.val) i p -
        rayProfile (fun i : ↥I => base i.val) j p|)
    (N : ℕ) :
    ∃ E : ℕ → ℕ, E 0 = 0 ∧ ∀ᶠ M : ℝ in atTop,
      ∀ (angles : Finset α) (θ : α → ℝ) (J : Finset ℕ) {X : ℝ} {C Q H : ℕ}
        {B ε δ : ℝ},
      J ⊆ range (N + 1) → angles.Nonempty → 2*(∑ I ∈ R.powerset, I.card) < J.card →
      1 ≤ X → 0 < C → (C:ℝ) ≤ M^A → 0 < Q → 0 ≤ δ →
      (∀ j ∈ J, ∀ i ∈ R, (index S (base i):ℝ)*M^E j ≤ (Q:ℝ)) →
      (∀ a ∈ angles, admissible H ε (θ a)) →
      (∀ I ∈ R.powerset,
        let n := Fintype.card (Option ↥I)
        let k := Fintype.card (Equiv.Perm (Option ↥I))
        k*(C*Q)^n ≤ H ∧ ((k*(C*Q)^n:ℕ):ℝ) ≤ B ∧ (I.card+1:ℝ)*(B*δ) ≤ ε) →
      ∃ j ∈ J, angles.card < 2*(angles.filter fun a =>
        ∀ I ∈ R.powerset, ∀ c : Option ↥I → ℤ, (∀ i, c i ≠ 0 ∧ (c i).natAbs ≤ C) →
          ∀ k : ℤ, δ < |θ a*((c none:ℝ)+∑ i : ↥I,
            (c (some i):ℝ)*rayPower (index S (base i.val)) (X*M^E j))-k|).card := by
  obtain ⟨E, e₀, Emono, sched⟩ := topHeavySchedule N R.card (c := (R.card + 1) * A + 1) pΔ
  refine ⟨E, e₀, ?_⟩
  have det (I : ↥R.powerset) := rayDet_ne_zero hs I.val base
    (fun i hi => basePos i ((mem_powerset.mp I.property) hi)) pL pΔ
    (fun i hi => bL i ((mem_powerset.mp I.property) hi)) (gap I.val I.property)
    (card_le_card (mem_powerset.mp I.property)) E Emono sched
  filter_upwards [eventually_all.mpr det, eventually_gt_atTop (1:ℝ)] with M all m
  intro angles θ J X C Q H B ε δ hJ non many pX pC cap pQ pd size adm budget
  let D := rayQuotient base X M E
  let V (i : ι) := rayPower (index S (base i)) X
  have reg (I) (hi : I ∈ R.powerset) : regularRows J I (rayRow I D C) H B := by
    obtain ⟨hH, hB, _⟩ := budget I hi
    intro e T rows
    have entry (u v : Option ↥I) : (T u v).natAbs ≤ C * Q := by
      obtain ⟨c, hc, z, g⟩ := rows u
      cases v with
      | none => rw [z]; exact (hc none).2.trans (Nat.le_mul_of_pos_right C pQ)
      | some i =>
        rw [g, Int.natAbs_mul, Int.natAbs_natCast]
        have le := (quotientUpper hs (base i) (basePos i (mem_powerset.mp hi i.property)) pX
          m.le (E (e u))).trans (size _ (e u).property i (mem_powerset.mp hi i.property))
        exact Nat.mul_le_mul (hc _).2 (Nat.cast_le.mp le)
    refine ⟨all ⟨I, hi⟩ J hJ pX pC cap e T rows, (detCap T entry).trans hH, ?_⟩
    intro i
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact (Nat.cast_le.mpr (adjCap T (Nat.mul_pos pC pQ) entry _ _)).trans hB
  obtain ⟨j, hj, h⟩ := commonRay angles J R (fun I => rayRow I D C)
    (fun a I => rayVector (θ a) V I) non many (fun a ha _ _ => adm a ha) pd
    (fun I hi => (budget I hi).2.2) reg
  refine ⟨j, hj, h.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  simp only [mem_filter] at ha
  obtain ⟨ha, fail⟩ := ha
  refine mem_filter.mpr ⟨ha, fun I hi c hc k => ?_⟩
  apply rayTest hj (fail I hi) (fun i => rayPower (index S (base i)) (X*M^E j)) ?_ c hc k
  intro i hi'
  exact (quotientFormula (base i) (basePos i (mem_powerset.mp hi hi'))
    (zero_lt_one.trans_le pX) m.le (E j)).symm

/-- **The elementary provider.** The ray-multiplier input of Theorem 2.8 holds
without any subspace theorem. The proof follows
`I4Contacto.Angles.r4RayMultipliers` line by line, except that the common
scale comes from `rayQuotientCommonElementary`. -/
theorem elementaryRayMultipliers : RayMultiplierSupply := by
  intro S ι α _ hs base distinct pos primitive d pd f A
  let J := rayScales ι
  let L := ∑ i, log (index S (base i))
  have pA : 0 < A := by dsimp [A]; omega
  have pL : 0 ≤ L := sum_nonneg fun _ _ => log_natCast_nonneg _
  have bL (i : ι) : log (index S (base i)) ≤ L :=
    single_le_sum (fun j _ => log_natCast_nonneg (index S (base j))) (mem_univ i)
  obtain ⟨Δ, pΔ, gap⟩ := coordinateGap hs base distinct pos primitive
  have gaps (I : Finset ι) (i j : Option ↥I) (ne : i ≠ j) (p : S)
      (h : 0 < rayProfile (fun i : ↥I => base i.val) i p) :
      Δ ≤ |rayProfile (fun i : ↥I => base i.val) i p -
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
    have h' : 0 < rayProfile base (Option.map Subtype.val i) p := by
      cases i <;> exact h
    have g := gap _ _ ne' p h'
    cases i <;> cases j <;> exact g
  let N0 := 2 * ∑ I ∈ (univ : Finset ι).powerset, I.card
  obtain ⟨E, e₀, quotient⟩ := rayQuotientCommonElementary (α := α) hs (univ : Finset ι) base
    (fun i _ => pos i) pL pΔ (A := (A : ℝ)) (fun i _ => bL i) (fun I _ => gaps I) N0
  let N := J.sup E
  let U := rayDetExponent f N A
  let C := U+A+11
  let B := rayErrorExponent C U
  have cr : U < C := by dsimp [C]; omega
  refine ⟨E, C, e₀, by dsimp [C, U, N, J]; omega, ?_⟩
  have Mbig := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually quotient
  have logBig := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop (1:ℝ))
  have baseBig : ∀ᶠ M : ℕ in atTop, ∀ i, index S (base i) ≤ M :=
    eventually_all.mpr fun i => eventually_ge_atTop (index S (base i))
  filter_upwards [Mbig, logBig, baseBig, eventually_ge_atTop (f+2),
    eventually_ge_atTop ((f+1).factorial), eventually_gt_atTop (13*(f+2)^f)] with
    M regular logM bases mf fac big
  intro angles θ X non pX adm
  have hM : 2 ≤ M := by omega
  have cp : 0 < M^A := Nat.pow_pos (by omega)
  have qp : 0 < M^(N+1) := Nat.pow_pos (by omega)
  have freq : f+2 ≤ M^3 :=
    mf.trans (by have u := Nat.pow_le_pow_right (by omega : 0 < M) (show 1 ≤ 3 by decide);
                 simpa using u)
  have cardJ : 2*(∑ I ∈ (univ : Finset ι).powerset, I.card) < J.card := by
    simp [J, rayScales]
  have sub : J ⊆ range (N0 + 1) := by
    simp only [J, rayScales, N0]
    exact range_subset_range.mpr (by omega)
  have entry (j : ℕ) (hj : j ∈ J) (i : ι) :
      (index S (base i):ℝ)*(M:ℝ)^E j ≤ (M^(N+1):ℕ) := by
    have le := le_sup (f:=E) hj
    exact_mod_cast ((Nat.mul_le_mul (bases i) (Nat.pow_le_pow_right (by omega) le)).trans_eq
      (by rw [pow_succ']))
  have size (I : Finset ι) :
      let n := Fintype.card (Option ↥I)
      let k := Fintype.card (Equiv.Perm (Option ↥I))
      k*(M^A*M^(N+1))^n ≤ M^(3*C) ∧
        ((k*(M^A*M^(N+1))^n:ℕ):ℝ) ≤ (M:ℝ)^U ∧
        (I.card+1:ℝ)*((M:ℝ)^U*(1/(M:ℝ)^B)) ≤ 1/(M:ℝ)^(40*C) := by
    have n : Fintype.card (Option ↥I) ≤ f+1 := by
      simpa only [Fintype.card_option, Fintype.card_coe] using Nat.succ_le_succ (card_le_univ I)
    have k : Fintype.card (Equiv.Perm (Option ↥I)) ≤ (Fintype.card (Option ↥I)).factorial :=
      (Fintype.card_perm).le
    have h := r4RayBudget (M:=M) hM (show f+1 ≤ M by omega) fac n k cr
    simp only [Fintype.card_option, Fintype.card_coe, Nat.cast_succ, U, B] at h ⊢
    exact h.2
  have cA : ((M^A:ℕ):ℝ) ≤ (M:ℝ)^(A:ℝ) := by rw [rpow_natCast, Nat.cast_pow]
  obtain ⟨j, hj, h⟩ := regular angles θ J sub non cardJ pX cp cA qp
    (show 0 ≤ (1/(M:ℝ)^B) by positivity) (fun j hj i _ => entry j hj i) adm (fun I _ => size I)
  refine ⟨j, hj, h.trans_le (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  simp only [mem_filter] at ha
  obtain ⟨ha, ar⟩ := ha
  let R (i : ι) := rayPower (index S (base i)) (X*M^E j)
  have good : signedNonresonance R (M^A) (1/(M:ℝ)^B) (θ a) := by
    intro h c hh hb cb
    apply circleDistance_lt.mpr
    intro k
    exact signedFrequency R (fun I => ar I (mem_powerset.mpr (subset_univ _))) h c hh hb cb k
  exact mem_filter.mpr ⟨ha, good, multiplier R pd hM big freq (θ a) good⟩

end StableI.Face
