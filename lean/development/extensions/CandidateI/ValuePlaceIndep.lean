import CandidateI.ValuePlaceBound
import CandidateI.ValuePlaceIndepDefs
import CandidateI.ValuePlaceZerosChain
import ArticleOne.BIndependent

/-!
# Corollary 15.4 (`valfinite`): independence of the integral class basis at a finite place

* `place_forced`: the φ-version of `I6B.forced`, from `AllZerosAt Ω` and `place_budget`.
* `integral_independent_place`: `IntegralIndependentAt Ω` for every complete ultrametric `Ω` in
  which `‖n‖ ≥ n ^ (-c)` for positive integers `n`, from `AllZerosAt Ω` and
  `IntegerRelationAt Ω`; the contradiction is `I6B.impossible` at the rate `2 λ / c`.
* `integralIndependentAt_finite`: the case `Ω = evaluationField v` of a finite place `v` of a
  number field `E` (`c = [E:ℚ]`), with the vanishing chain `allZerosAt`, `integerRelationAt`.
-/

noncomputable section
namespace CandidateI.ValuePlace
open ArticleI I6B I6B.Elim MvPolynomial
open scoped Classical

section Forced
variable {Ω : Type} [NormedField Ω]
variable {S : Alphabet} {M b D l C F U : ℕ} {e : S → ℕ} {I : Type} [Fintype I] {α : K}

/-- **The φ-version of `I6B.forced`.** -/
theorem place_forced [CompleteSpace Ω] [IsUltrametricDist Ω] (hz : AllZerosAt Ω)
    (a : I → Weight S M b D) (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (int : ∀ i, Integral (a i)) (mass : ∀ i, (a i).massBound ≤ C)
    {A : ℝ} (avg : ∀ i, avgFactor (a i) ≤ A)
    (hl : 0 < l) (t : List S) (p : ∀ i, Periodic (chain D l (a i).seq t))
    (φ : K →+* Ω) (hα : PDisc φ α) (Λ : Lattice α) (pf : 0 < F)
    {P : MvPolynomial I K} (hp : P ≠ 0) (bp : ∀ s, smallInt U (P.coeff s))
    (x : I → Ω) (vx : PValues φ (series a) α x) (rel : P.eval₂ φ x = 0)
    {c : ℕ} (pc : 0 < c) (natb : ∀ n : ℕ, 0 < n → ((n : ℝ)^c)⁻¹ ≤ ‖(n : Ω)‖)
    (Z N : ℕ) :
    let R := factor D l t*N
    let L := modulus S M R
    let J := (inner S N).card
    ∃ k : ℕ, k ≤ Fintype.card I * (band S N (factor D l t)).card ∧
      (J : ℝ) * placeRate φ α c ≤ bill S k (ySize Λ F P.totalDegree k)
        (testHeight Λ F N J M b D C R L k P U) (J/F+1) N Z b D L A := by
  intro R L J
  obtain ⟨k,v,Q,card,src,_,deg,h,bd,ord,zeros⟩ :=
    hz φ a hs hm hb norm ind int mass hl t p hα Λ pf hp bp x vx rel N
  have E (j : Fin k) : ∃ i, ∃ r : ℕ, 0 < r ∧ (v j).seq = liftSeq r (a i).seq := by
    obtain ⟨i,r,hr,eq⟩ := src j
    refine ⟨i,r,?_,eq⟩
    obtain ⟨w,rfl⟩ := (Finset.mem_filter.mp hr).2.1
    exact dil_pos hs w
  let H := testHeight Λ F N J M b D C R L k P U
  let cap := orderCap S H k (ySize Λ F P.totalDegree k) b D L
  have bound : 1 + (testSeries v Q).order ≤ ((cap+N+Z : ℕ) : ℕ∞) :=
    ord.trans (by exact_mod_cast (show cap ≤ cap+N+Z by omega))
  exact ⟨k,card,place_budget a hs int avg v Q E deg h bd (by positivity) bound φ hα pc natb zeros⟩

end Forced

section Independent
variable {Ω : Type} [NormedField Ω]

/-- **`IntegralIndependentAt Ω`** for a complete ultrametric field with `‖n‖ ≥ n ^ (-c)`. -/
theorem integral_independent_place [CompleteSpace Ω] [IsUltrametricDist Ω]
    (hz : AllZerosAt Ω) (hi : IntegerRelationAt Ω) {c : ℕ} (pc : 0 < c)
    (natb : ∀ n : ℕ, 0 < n → ((n : ℝ)^c)⁻¹ ≤ ‖(n : Ω)‖) : IntegralIndependentAt Ω := by
  intro S M b D e I _ α φ a hs many hm hb norm ind int hα x vx
  by_contra dep
  obtain ⟨P,ne,rel⟩ := hi φ x dep
  let Q := MvPolynomial.map (Int.castRingHom K) P
  have hp : Q ≠ 0 := (MvPolynomial.map_injective _ (Int.cast_injective (α := K))).ne ne
    |>.trans_eq (map_zero _)
  let U := ∑ s ∈ P.support, (P.coeff s).natAbs
  have bp (s) : smallInt U (Q.coeff s) := by
    refine ⟨P.coeff s,by simp [Q,MvPolynomial.coeff_map],?_⟩
    by_cases h : s ∈ P.support
    · exact Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _) h
    have z : P.coeff s = 0 := Classical.byContradiction fun ne => h (MvPolynomial.mem_support_iff.mpr ne)
    simp [z]
  obtain ⟨l,pl,_,t,_,_,pm,h⟩ := simultaneous_period hs hm hb norm D
  have p (i : I) : Periodic (chain D l (a i).seq t) := ⟨_,pm,h _⟩
  let c' := factor D l t
  obtain ⟨Λ⟩ := lattice_exists α
  have rp := placeRate_pos φ hα pc
  obtain ⟨F,pf,pay⟩ := choose_F (2*placeRate φ α c) (by linarith)
  obtain ⟨C,hC⟩ := uniform_nat (fun i => (a i).massBound)
  obtain ⟨A,hA⟩ := uniform_nat (fun i => avgFactor (a i))
  let N := fun n : ℕ => prodBase S ^ (n+2)
  let J := fun n => (inner S (N n)).card
  let L := fun n => modulus S M (c'*N n)
  choose k card low using fun n => place_forced hz a hs hm hb norm ind int
    (C := C) (fun i => (hC i).le) (A := (A : ℝ)) (fun i => (hA i).le) pl t p φ hα Λ pf hp bp
    x vx rel pc natb 0 (N n)
  obtain ⟨g⟩ := (show Nonempty S from Fintype.card_pos_iff.mp (by simpa using
    (show 0 < S.card by omega)))
  have n' : Exponential N := Exponential.geom _
  have j' : Exponential J := n'.mono (fun n => (Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
  have r := (Exponential.const c').mul n'
  have ls := modulus_size hs M r
  have pk := narrow.band S g hs c' (Fintype.card I) n' card
  have ph := test_size Λ F M b D C U Q n' j' r ls pk.modest
  obtain ⟨a₀,up⟩ := bill_size S b D 0 A pf (by omega : 1 ≤ S.card-1) pk
    (pk.y Λ F Q.totalDegree) ph ls n' J
  have half : 2*placeRate φ α c/2 = placeRate φ α c := by ring
  apply impossible (J := J) (r := S.card-1) (by linarith : 0 < 2*placeRate φ α c) pf pay _ a₀
    (fun n => by rw [half]; exact (low n).trans (up n))
  intro n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ S.card)]
  exact inner_lower hs g (n+2)

end Independent

section Finite
variable {E : Type} [Field E] [NumberField E]

/-- **`IntegralIndependentAt` at every finite place** of a number field. -/
theorem integralIndependentAt_finite (v : NumberField.FinitePlace E) :
    IntegralIndependentAt (I4Descenso.evaluationField (.inr v : I4Descenso.Place E)) :=
  @integral_independent_place _ _ _ (finite_ultra v) (allZerosAt _) (integerRelationAt _) _
    Module.finrank_pos (finite_natb v)

end Finite

end CandidateI.ValuePlace
