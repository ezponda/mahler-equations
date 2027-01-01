import WindowSlotWords

/-! Restore the original occurrence tags and exponents from slot
words and the labelled ray word, before any coefficient is summed. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y I π : Type} {g : X ⊕ Y → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}
variable {positions : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (s : SlotSpec I π positions) [Fintype I]

def combineTags
    (mix : ∀ i : MixedCopy m, CopyTag (e := e) (N := N) (mixedLabel m i))
    (ray : ∀ i : RayCopy m, CopyTag (e := e) (N := N) (rayLabel m i)) :
    OperatorLabels e m N :=
  let part : ∀ j : MixedCopy m ⊕ RayCopy m, CopyTag (e := e) (N := N) (splitCopies m j)
    | .inl j => mix j
    | .inr j => ray j
  fun i => (splitCopies m).apply_symm_apply i ▸ part ((splitCopies m).symm i)

theorem combineTags_mixed
    (mix : ∀ i : MixedCopy m, CopyTag (e := e) (N := N) (mixedLabel m i))
    (ray : ∀ i : RayCopy m, CopyTag (e := e) (N := N) (rayLabel m i)) (i : MixedCopy m) :
    combineTags mix ray (mixedLabel m i) = mix i := by
  change combineTags mix ray (splitCopies m (.inl i)) = _
  rfl

theorem combineTags_ray
    (mix : ∀ i : MixedCopy m, CopyTag (e := e) (N := N) (mixedLabel m i))
    (ray : ∀ i : RayCopy m, CopyTag (e := e) (N := N) (rayLabel m i)) (i : RayCopy m) :
    combineTags mix ray (rayLabel m i) = ray i := by
  change combineTags mix ray (splitCopies m (.inr i)) = _
  rfl

variable {h : ℕ}

def RestoredWord.tags (a : RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h) :
    Outer e m N :=
  labelsToOuter e m N (combineTags
    (fun i => a.1.1.apply_symm_apply i ▸ (a.1.2 (a.1.1.symm i)).val.1)
    (fun j => (a.2.val j).1))

def RestoredWord.seedIndex (a : RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h) :
    copies m → ℕ :=
  Sum.elim (fun i => (a.1.2 (a.1.1.symm i)).val.2.1.val) (fun j => (a.2.val j).2.val) ∘
    (splitCopies m).symm

def RestoredWord.filterIndex (a : RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h)
    (k : positions) : ℕ :=
  ∑ j : I, ((a.1.2 j).val.2.2 k).val

variable (a : RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h)

private theorem transport_at_apply {A B : Type} {T : B → Type}
    (σ : A ≃ B) (f : ∀ j, T (σ j)) (j : A) :
    (σ.apply_symm_apply (σ j) ▸ f (σ.symm (σ j)) : T (σ j)) = f j := by
  suffices ∀ (k : A), k = j → ∀ hk : σ k = σ j, (hk ▸ f k : T (σ j)) = f j from
    this _ (σ.symm_apply_apply j) _
  intro k eq hk
  subst k
  rfl

omit [Fintype I] in
theorem RestoredWord.tag_mixed (j : I) :
    chooseTag e (a.tags s) (mixedLabel m (a.1.1 j)) = (a.1.2 j).val.1.val := by
  rw [RestoredWord.tags,chooseTag_labelsToOuter,combineTags_mixed]
  let T (i : MixedCopy m) : Type := ↥(CopyTag (e := e) (N := N) (mixedLabel m i))
  let f (k : I) : T (a.1.1 k) := (a.1.2 k).val.1
  have eq := transport_at_apply (T := T) a.1.1 f j
  exact congrArg (fun x : T (a.1.1 j) => x.val) eq

omit [Fintype I] in
theorem RestoredWord.tag_ray (j : RayCopy m) :
    chooseTag e (a.tags s) (rayLabel m j) = (a.2.val j).1.val := by
  rw [RestoredWord.tags,chooseTag_labelsToOuter,combineTags_ray]

omit [Fintype I] in
@[simp] theorem RestoredWord.seedIndex_mixed (j : I) :
    a.seedIndex s (mixedLabel m (a.1.1 j)) = (a.1.2 j).val.2.1.val := by
  change a.seedIndex s (splitCopies m (.inl (a.1.1 j))) = _
  unfold RestoredWord.seedIndex
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  change ((a.1.2 (a.1.1.symm (a.1.1 j))).val.2.1.val) = _
  rw [Equiv.symm_apply_apply]

omit [Fintype I] in
@[simp] theorem RestoredWord.seedIndex_ray (j : RayCopy m) :
    a.seedIndex s (rayLabel m j) = (a.2.val j).2.val := by
  change a.seedIndex s (splitCopies m (.inr j)) = _
  simp [RestoredWord.seedIndex]

theorem RestoredWord.filterIndex_on (j : I) (k : positions) (owner : s.near j k)
    (disjoint : ∀ j j' k, s.near j k → s.near j' k → j = j') :
    a.filterIndex s k = ((a.1.2 j).val.2.2 k).val := by
  unfold RestoredWord.filterIndex
  exact sum_eq_single_of_mem j (mem_univ j) fun j' _ dj =>
    (a.1.2 j').property.off k (fun near => dj (disjoint j' j k near owner))

theorem RestoredWord.filterIndex_off (k : positions) (owner : ∀ j, ¬s.near j k) :
    a.filterIndex s k = 0 := by
  unfold RestoredWord.filterIndex
  exact sum_eq_zero fun j _ => (a.1.2 j).property.off k (owner j)

omit [Fintype I] in
theorem RestoredWord.seedDilation_mixed (j : I) :
    dilateAt e (a.tags s) (mixedLabel m (a.1.1 j)) =
      copyDilation (mixedLabel m (a.1.1 j)) (a.1.2 j).val.1 := by
  unfold dilateAt copyDilation
  rw [a.tag_mixed s]

omit [Fintype I] in
theorem RestoredWord.seedDilation_ray (j : RayCopy m) :
    dilateAt e (a.tags s) (rayLabel m j) = copyDilation (rayLabel m j) (a.2.val j).1 := by
  unfold dilateAt copyDilation
  rw [a.tag_ray s]

omit [Fintype I] in
theorem RestoredWord.seedSeries_mixed (j : I) :
    seedAt e (a.tags s) (mixedLabel m (a.1.1 j)) =
      copySeed (mixedLabel m (a.1.1 j)) (a.1.2 j).val.1 := by
  unfold seedAt copySeed
  rw [a.tag_mixed s]

omit [Fintype I] in
theorem RestoredWord.seedSeries_ray (j : RayCopy m) :
    seedAt e (a.tags s) (rayLabel m j) = copySeed (rayLabel m j) (a.2.val j).1 := by
  unfold seedAt copySeed
  rw [a.tag_ray s]

/-- Every reconstructed term has the exact total degree, independently
of its cap. In particular slot contributions do not enter the ray sum. -/
theorem RestoredWord.degree :
    (∑ k : positions, a.filterIndex s k * H k.val) +
      (∑ i : copies m, a.seedIndex s i * dilateAt e (a.tags s) i) =
    (∑ j, s.target j) + h := by
  rw [sum_splitCopies m]
  have mix : (∑ i : MixedCopy m, a.seedIndex s (mixedLabel m i) *
      dilateAt e (a.tags s) (mixedLabel m i)) =
      ∑ j, (a.1.2 j).val.2.1.val * copyDilation (mixedLabel m (a.1.1 j)) (a.1.2 j).val.1 := by
    rw [← Equiv.sum_comp a.1.1]
    simp_rw [a.seedIndex_mixed s,a.seedDilation_mixed s]
  rw [mix]
  simp_rw [a.seedIndex_ray s,a.seedDilation_ray s]
  rw [a.2.property.degree]
  simp only [RestoredWord.filterIndex,sum_mul]
  rw [sum_comm (s := (univ : Finset positions)),← add_assoc,add_comm
    (∑ j, ∑ k : positions, ((a.1.2 j).val.2.2 k).val * H k.val),← sum_add_distrib]
  exact congrArg (· + h) (sum_congr rfl fun j _ => (a.1.2 j).property.degree)

end ArticleI.Manuscript.WindowRawArrays
