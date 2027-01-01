import CandidateI.Thin.FinalSeries

/-!
# Article I, Lemmas 6.2 and 9.13: the number fields that contain the data of a list

`CandidateI.Trace.TransferField.transfer` and `CandidateI.Sections.lemma_9_13_field` take any number field `E` that contains
`α`, the coefficients of the symbols and the values of the characters of the seeds that occur in them. Such fields exist:

* `fraction_coeff`: the coefficients of a fraction `N/D`, `D(0) = 1`, lie in every field containing those of `N` and `D`.
* `data_in_field`: there is a finite set `s` such that every field containing `s` satisfies both conditions.
* `data_field`, `data_field_above`: a number field with both conditions that contains `α`, and one that also contains a given
  number field `E₀`.
No external input is used.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField
open scoped Classical

namespace CandidateI.Sections
noncomputable section

/-- The coefficients of `N/D` with `D(0) = 1` lie in every field that contains the coefficients of `N` and `D`. -/
theorem fraction_coeff {S : Alphabet} (E : IntermediateField ℚ K) {N D : MvPolynomial S K} {C : RowRing S}
    (one : MvPolynomial.constantCoeff D = 1) (eq : (D : RowRing S) * C = (N : RowRing S))
    (hD : ∀ b, D.coeff b ∈ E) (hN : ∀ b, N.coeff b ∈ E) (b : S →₀ ℕ) : MvPowerSeries.coeff b C ∈ E := by
  have lifted (P : MvPolynomial S K) (hP : ∀ b, P.coeff b ∈ E) :
      ∃ q : MvPowerSeries S E, MvPowerSeries.map (algebraMap E K) q = (P : RowRing S) := by
    obtain ⟨q, hq⟩ : ∃ q : MvPowerSeries S E, ∀ b, MvPowerSeries.coeff b q = ⟨P.coeff b, hP b⟩ :=
      ⟨fun b => ⟨P.coeff b, hP b⟩, fun _ => rfl⟩
    refine ⟨q, MvPowerSeries.ext fun b => ?_⟩
    rw [MvPowerSeries.coeff_map, hq, MvPolynomial.coeff_coe]
    rfl
  obtain ⟨d, hd⟩ := lifted D hD
  obtain ⟨n, hn⟩ := lifted N hN
  have d0 : MvPowerSeries.constantCoeff d ≠ 0 := by
    intro z
    have h := congrArg (MvPowerSeries.coeff 0) hd
    rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, z, map_zero,
      MvPolynomial.coeff_coe, ← MvPolynomial.constantCoeff_eq, one] at h
    exact zero_ne_one h
  have inv : MvPowerSeries.map (algebraMap E K) d⁻¹ * (D : RowRing S) = 1 := by
    rw [← hd, ← map_mul, MvPowerSeries.inv_mul_cancel _ d0, map_one]
  have e : MvPowerSeries.map (algebraMap E K) (d⁻¹ * n) = C := by
    rw [map_mul, hn, ← eq, ← mul_assoc, inv, one_mul]
  rw [← e, MvPowerSeries.coeff_map]
  exact Subtype.coe_prop _

variable {S : Alphabet} {L : Labels} {I : Type} [Fintype I]

/-- **The data of a list lie in every field containing a finite set `s`**: the coefficients of the symbols and the values of
the characters of all labels. Uses: none. -/
theorem data_in_field (B : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (B i l)) :
    ∃ s : Finset K, ∀ E : IntermediateField ℚ K, (s : Set K) ⊆ E →
      (∀ i l b, MvPowerSeries.coeff b (B i l) ∈ E) ∧
      ∀ (l : L) (χ : ArticleI.Label), l.val = some χ → ∀ x : ZMod χ.level, χ.χ x ∈ E := by
  have sym (x : I × L) : ∃ t : Finset K, ∀ E : IntermediateField ℚ K, (t : Set K) ⊆ E →
      ∀ b, MvPowerSeries.coeff b (B x.1 x.2) ∈ E := by
    obtain ⟨N, D, one, eq⟩ := reg x.1 x.2
    refine ⟨D.support.image (fun b => D.coeff b) ∪ N.support.image (fun b => N.coeff b), fun E sub =>
      fraction_coeff E one eq (fun b => ?_) fun b => ?_⟩
    · by_cases h : D.coeff b = 0
      · exact h ▸ E.zero_mem
      · exact sub (mem_coe.mpr (mem_union_left _ (mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr h))))
    · by_cases h : N.coeff b = 0
      · exact h ▸ E.zero_mem
      · exact sub (mem_coe.mpr (mem_union_right _ (mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr h))))
  have chr (l : L) : ∃ t : Finset K, ∀ χ : ArticleI.Label, l.val = some χ → ∀ x : ZMod χ.level, χ.χ x ∈ t := by
    rcases h : l.val with _ | χ
    · exact ⟨∅, fun χ e => absurd e (by simp)⟩
    · have : NeZero χ.level := ⟨χ.positive.ne'⟩
      refine ⟨univ.image fun x : ZMod χ.level => χ.χ x, fun χ' e x => ?_⟩
      obtain rfl := Option.some.inj e
      exact mem_image_of_mem _ (mem_univ x)
  choose t ht using sym
  choose v hv using chr
  refine ⟨univ.biUnion t ∪ univ.biUnion v, fun E sub => ⟨fun i l => ht (i, l) E fun x hx => ?_, fun l χ h x => ?_⟩⟩
  · exact sub (mem_coe.mpr (mem_union_left _ (mem_biUnion.mpr ⟨_, mem_univ _, hx⟩)))
  · exact sub (mem_coe.mpr (mem_union_right _ (mem_biUnion.mpr ⟨_, mem_univ _, hv l χ h x⟩)))

/-- Above every number field `E₀` there is a number field `E` with `α ∈ E` that satisfies the two conditions of
`lemma_9_13_field` and of `CandidateI.Trace.TransferField.transfer`. Uses: none. -/
theorem data_field_above (B : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (B i l)) (α : K)
    (E₀ : IntermediateField ℚ K) [NumberField E₀] :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E), E₀ ≤ E ∧ α ∈ E ∧
      (∀ i l b, MvPowerSeries.coeff b (B i l) ∈ E) ∧
      ∀ (l : L) (χ : ArticleI.Label), l.val = some χ → (∃ i, B i l ≠ 0) → ∀ n : ℕ, χ.χ (n : ZMod χ.level) ∈ E := by
  obtain ⟨s, hs⟩ := data_in_field B reg
  obtain ⟨E, nf, le, sub⟩ := CandidateI.Thin.Final.field_exists E₀ (insert α s)
  obtain ⟨h1, h2⟩ := hs E fun x hx => sub (mem_coe.mpr (mem_insert_of_mem hx))
  exact ⟨E, nf, le, sub (mem_coe.mpr (mem_insert_self _ _)), h1, fun l χ h _ n => h2 l χ h n⟩

/-- There is a number field `E` with `α ∈ E` that satisfies the two conditions of `lemma_9_13_field` and of
`CandidateI.Trace.TransferField.transfer`. Uses: none. -/
theorem data_field (B : I → L → RowRing S) (reg : ∀ i l, RegularOperator S (B i l)) (α : K) :
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E), α ∈ E ∧
      (∀ i l b, MvPowerSeries.coeff b (B i l) ∈ E) ∧
      ∀ (l : L) (χ : ArticleI.Label), l.val = some χ → (∃ i, B i l ≠ 0) → ∀ n : ℕ, χ.χ (n : ZMod χ.level) ∈ E := by
  have fin : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({α} : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have number : NumberField (IntermediateField.adjoin ℚ ({α} : Set K)) :=
    { to_charZero := inferInstance, to_finiteDimensional := fin }
  obtain ⟨E, nf, -, h⟩ := data_field_above B reg α (IntermediateField.adjoin ℚ ({α} : Set K))
  exact ⟨E, nf, h⟩

end
end CandidateI.Sections
