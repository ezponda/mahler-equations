import EvertseDescentOnRelation
import EvertseDescentCover

/-! Evertse's rational nonzero-subsum estimate, by strong induction on
the number of coordinates. The only arithmetic input is the rational
p-adic subspace theorem. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators Classical NNReal

/-- Transport the estimate along an enumeration of a coordinate set. -/
theorem partialEstimateTransport {I J : Type} [Fintype J] {S : Alphabet}
    (A : Finset I) (e : J ↪ I) (labels : univ.map e = A) (ε C : ℝ)
    (bound : PartialEstimate S (univ : Finset J) ε C) : PartialEstimate S A ε C := by
  intro T x nz
  let y (j : J) := x (e j)
  have yn : NonvanishingSubsums univ y := by
    intro B _ hn
    have mapped : B.map e ⊆ A := by rw [← labels]; exact map_subset_map.mpr (subset_univ _)
    have h := nz (B.map e) mapped hn.map
    rwa [sum_map] at h
  have maxEq (v : SelectedPlace S) : placeMaximum v univ y = placeMaximum v A x := by
    rw [← labels]
    let f (i : I) : ℝ≥0 := ⟨placeValue v (x i : ℚ),placeValue_nonneg v _⟩
    change (↑(univ.sup (f ∘ e)) : ℝ) = ↑((univ.map e).sup f)
    rw [Finset.sup_map]
  have productEq : maximaProduct univ T y = maximaProduct A T x := prod_congr rfl fun v _ => maxEq v
  have coordinateEq : coordinateProduct S univ y = coordinateProduct S A x := by
    rw [← labels,coordinateProduct,coordinateProduct,prod_map]
  have totalEq : totalProduct univ T y = totalProduct A T x := by
    unfold totalProduct
    rw [← labels,sum_map]
  have proof := bound T y yn
  rwa [productEq,maxEq,coordinateEq,totalEq] at proof

private theorem partialEstimate_one (S : Alphabet) (hs : PrimeSet S) {ε : ℝ} (ep : 0 < ε) :
    PartialEstimate S (univ : Finset (Fin 1)) ε 1 := by
  intro T x nz
  have xnz : x 0 ≠ 0 := nz.nonzero (mem_univ _)
  have maxSingle (v : SelectedPlace S) : placeMaximum v univ x = placeValue v (x 0 : ℚ) := by
    obtain ⟨i,_,h⟩ := placeMaximum_attained v (⟨0,mem_univ _⟩ : (univ : Finset (Fin 1)).Nonempty) x
    have eq : i = 0 := Subsingleton.elim _ _
    rwa [eq] at h
  have totalEq : totalProduct univ T x = maximaProduct univ T x := by
    apply prod_congr rfl
    intro v _
    rw [Fin.sum_univ_one,maxSingle]
  have C : 1 ≤ coordinateProduct S univ x :=
    coordinateProduct_ge_one _ hs _ x (fun i _ => by rw [show i = 0 from Subsingleton.elim _ _]; exact xnz)
  have H : 1 ≤ placeMaximum (none : SelectedPlace S) univ x := by
    rw [maxSingle,placeValue_infinite_int]
    exact_mod_cast (Int.natAbs_pos.mpr xnz)
  have exp := Real.rpow_le_one_of_one_le_of_nonpos H (by linarith : -ε ≤ 0)
  have Mn : 0 ≤ maximaProduct univ T x := prod_nonneg fun _ _ => by unfold placeMaximum; positivity
  rw [totalEq,one_mul]
  calc
    _ ≤ maximaProduct univ T x * 1 := mul_le_mul_of_nonneg_left exp Mn
    _ ≤ _ := by rw [mul_one]; exact le_mul_of_one_le_left Mn C

private theorem partialEstimateFinOfSubspace (subspace : RationalPadicSubspaceTheorem)
    (S : Alphabet) (hs : PrimeSet S) (n : ℕ) (hn : 0 < n) (ε : ℝ) (ep : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ PartialEstimate S (univ : Finset (Fin n)) ε C := by
  classical
  induction n using Nat.strong_induction_on generalizing ε with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      exact ⟨1,zero_lt_one,partialEstimate_one S hs ep⟩
    have large : 2 ≤ n := by omega
    obtain ⟨W,proper,cover⟩ := descentBadTuplesCover subspace large S hs ε ep
    have smaller (A : Finset (Fin n)) (h : A ⊂ (univ : Finset (Fin n))) (hne : A.Nonempty) :
        ∃ c : ℝ, 0 < c ∧ PartialEstimate S A (ε/2) c := by
      have count : A.card < n := by simpa using card_lt_card h
      obtain ⟨c,cp,est⟩ := ih A.card count hne.card_pos (ε/2) (by linarith)
      let f : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
      let e : Fin A.card ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
      have map : univ.map e = A := by
        ext i
        constructor
        · intro hi
          obtain ⟨j,_,hj⟩ := mem_map.mp hi
          exact hj ▸ (f j).property
        · intro hi
          exact mem_map.mpr ⟨f.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (f.apply_symm_apply ⟨i,hi⟩)⟩
      exact ⟨c,cp,partialEstimateTransport A e map (ε/2) c est⟩
    choose d u dpos omitted relation using fun U : W => subspaceTotalRelation U.val (proper _ U.property)
    choose c cpos estimate using fun U : W =>
      finiteRelationDescent hs ep (dpos U) (u U) (omitted U) smaller
    obtain ⟨C,Cp,Cle⟩ := finitePositiveMinimum c cpos
    refine ⟨min 1 C,lt_min zero_lt_one Cp,?_⟩
    intro T x nz
    let H : ℝ := minimalTupleHeight x
    have Pn : 0 ≤ maximaProduct univ T x := prod_nonneg fun _ _ => by unfold placeMaximum; positivity
    have Hn : 0 ≤ H := by dsimp [H]; positivity
    rw [placeMaximum_infinite]
    change min 1 C * maximaProduct univ T x * H^(-ε) ≤
      coordinateProduct S univ x * totalProduct univ T x
    by_cases bad : coordinateProduct S univ x * totalProduct univ T x <
        maximaProduct univ T x * H^(-ε)
    · obtain ⟨U,hU,inside⟩ := cover T x (fun i => nz.nonzero (mem_univ i)) bad
      let V : W := ⟨U,hU⟩
      have est := estimate V T x nz (relation V x inside)
      rw [placeMaximum_infinite] at est
      have cmin : min 1 C ≤ c V := (min_le_right _ _).trans (Cle V)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cmin Pn)
        (Real.rpow_nonneg Hn _)).trans est
    · have h₁ : min 1 C * maximaProduct univ T x ≤ maximaProduct univ T x :=
        mul_le_of_le_one_left Pn (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg Hn _)).trans (le_of_not_gt bad)

/-- Evertse's partial-sum bound over the rationals, obtained from the
rational p-adic subspace theorem. -/
theorem rationalPartialSumBoundOfSubspace (subspace : RationalPadicSubspaceTheorem) :
    RationalPartialSumBound := by
  intro I A hA S hs ε ep
  classical
  obtain ⟨C,Cp,est⟩ := partialEstimateFinOfSubspace subspace S hs A.card hA.card_pos ε ep
  let f : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let e : Fin A.card ↪ I := f.toEmbedding.trans (Function.Embedding.subtype _)
  have map : univ.map e = A := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,hj⟩ := mem_map.mp hi
      exact hj ▸ (f j).property
    · intro hi
      exact mem_map.mpr ⟨f.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (f.apply_symm_apply ⟨i,hi⟩)⟩
  exact ⟨C,Cp,partialEstimateTransport A e map ε C est⟩

/-- Evertse's primitive finiteness input for A.2, at every length. -/
theorem primitiveBandFinitenessOfSubspace (subspace : RationalPadicSubspaceTheorem)
    (S : Alphabet) (hs : PrimeSet S) (n : ℕ) : PrimitiveBandFiniteness S (Fin n) :=
  primitiveBandFinitenessOfPartialBound (rationalPartialSumBoundOfSubspace subspace) S hs n

end ArticleI.Manuscript
