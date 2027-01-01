import EvertseDescentTransfer

/-! Join the estimates from the two parts of one exceptional relation. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators Classical

/-- A positive minimum can be chosen uniformly over a finite profile
type, including the empty profile type. -/
theorem finitePositiveMinimum {J : Type} [Finite J] (f : J → ℝ)
    (pos : ∀ j, 0 < f j) : ∃ C : ℝ, 0 < C ∧ ∀ j, C ≤ f j := by
  classical
  letI := Fintype.ofFinite J
  rcases isEmpty_or_nonempty J with empty|ne
  · exact ⟨1,zero_lt_one,fun j => isEmptyElim j⟩
  · obtain ⟨j,_,le⟩ := exists_min_image (univ : Finset J) f univ_nonempty
    exact ⟨f j,pos j,fun i => le i (mem_univ _)⟩

/-- Split the places according to the part containing a maximum.
The cross maximum belongs to both shorter estimates and cancels. -/
theorem joinDescentEstimates {I : Type} {S : Alphabet} (hs : PrimeSet S)
    {U A B : Finset I} (subset : A ⊆ U) (hA : A.Nonempty) (Bdef : B = U \ A)
    {T V : Finset (SelectedPlace S)} (Vsub : V ⊆ T)
    (x : I → ℤ) (xn : NonvanishingSubsums U x) (η c₁ c₂ : ℝ) (c₂p : 0 < c₂)
    (chosenA : ∀ v ∈ T \ V, placeMaximum v A x = placeMaximum v U x)
    (chosenB : ∀ v ∈ V, placeMaximum v B x = placeMaximum v U x)
    (lowerA : c₁ * maximaProduct A T x *
        (placeMaximum (none : SelectedPlace S) U x)^(-η/2) ≤
          coordinateProduct S A x * totalProduct U T x)
    (lowerB : c₂ * maximaProduct B V x *
        (placeMaximum (none : SelectedPlace S) U x)^(-η/2) ≤
          coordinateProduct S B x * maximaProduct A V x) :
    (c₁*c₂) * maximaProduct U T x * (placeMaximum (none : SelectedPlace S) U x)^(-η) ≤
      coordinateProduct S U x * totalProduct U T x := by
  let H := placeMaximum (none : SelectedPlace S) U x
  have Hp : 0 < H := placeMaximum_pos hs none (hA.mono subset) x (fun _ hi => xn.nonzero hi)
  have cutPos : 0 < maximaProduct A V x :=
    prod_pos (fun v _ => placeMaximum_pos hs v hA x (fun _ hi => xn.nonzero (subset hi)))
  have splitA : maximaProduct A T x = maximaProduct U (T \ V) x * maximaProduct A V x := by
    unfold maximaProduct
    rw [← prod_sdiff Vsub]
    congr 1
    exact prod_congr rfl chosenA
  have splitB : maximaProduct B V x = maximaProduct U V x := prod_congr rfl chosenB
  have splitU : maximaProduct U (T \ V) x * maximaProduct U V x = maximaProduct U T x :=
    prod_sdiff Vsub
  have coord : coordinateProduct S B x * coordinateProduct S A x = coordinateProduct S U x := by
    unfold coordinateProduct
    rw [Bdef,prod_sdiff subset]
  have powers : H^(-η/2) * H^(-η/2) = H^(-η) := by rw [← Real.rpow_add Hp]; congr 1; ring
  have ann : 0 ≤ coordinateProduct S A x :=
    zero_le_one.trans (coordinateProduct_ge_one _ hs A x (fun i hi => xn.nonzero (subset hi)))
  have lnn : 0 ≤ totalProduct U T x := prod_nonneg fun v _ => placeValue_nonneg v _
  have mbnn : 0 ≤ maximaProduct B V x := prod_nonneg fun v _ => by
    unfold placeMaximum
    positivity
  have Bnn : 0 ≤ c₂ * maximaProduct B V x * H^(-η/2) :=
    mul_nonneg (mul_nonneg c₂p.le mbnn) (Real.rpow_nonneg Hp.le _)
  have both := mul_le_mul lowerA lowerB Bnn (mul_nonneg ann lnn)
  apply le_of_mul_le_mul_right _ cutPos
  calc
    _ = (c₁ * maximaProduct A T x * H^(-η/2)) *
        (c₂ * maximaProduct B V x * H^(-η/2)) := by
      change (c₁*c₂) * maximaProduct U T x * H^(-η) * maximaProduct A V x = _
      rw [← splitU,← powers,splitA,splitB]
      ring
    _ ≤ (coordinateProduct S A x * totalProduct U T x) *
        (coordinateProduct S B x * maximaProduct A V x) := both
    _ = _ := by rw [← coord]; ring

end ArticleI.Manuscript
