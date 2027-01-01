import BandCandidates

/-! Simultaneous bases for the ordered slots of the mixed tensor. -/
namespace ArticleI.Manuscript
open Finset MvPowerSeries
open scoped Classical

/-- The basis in each slot is formed at the same scale. The choices
exclude all fixed centres and every chosen exponent of any other slot.
The number of forbidden centres is bounded by the original slot sizes. -/
theorem bandChooseAllSlotBases (S : Alphabet) (hs : PrimeSet S)
    {J : Type} [Fintype J] (I : J → Type) [∀ j, Fintype (I j)]
    (B : ∀ j, I j → RowRing S) (regular : ∀ j i, RegularOperator S (B j i))
    (indep : ∀ j, LinearIndependent K ((rayOperators S).mkQ ∘ B j)) (F : ℕ) :
    ∃ (C η L₀ : ℝ), 1 < C ∧ 0 < η ∧ 1 < L₀ ∧
      ∀ L ≥ L₀, ∀ centres : Finset (S → ℝ), centres.card ≤ F →
        ∃ a : ∀ j : J, Fin (Fintype.card (I j)) → S →₀ ℕ,
          (∀ j v, L ≤ (index S (a j v) : ℝ) ∧ (index S (a j v) : ℝ) ≤ C*L ∧
            ∀ c ∈ centres, η ≤ ‖(fun p : S => (a j v p : ℝ)/Real.log L) - c‖) ∧
          (∀ j, LinearIndependent K (fun v i => coeff (a j v) (B j i))) ∧
          (∀ j, Submodule.span K (Set.range (fun v i => coeff (a j v) (B j i))) = ⊤) ∧
          (∀ j k, j ≠ k → ∀ v w, η ≤ ‖(fun p : S => (a j v p : ℝ)/Real.log L) -
            (fun p : S => (a k w p : ℝ)/Real.log L)‖) := by
  classical
  let total := F+∑ j, Fintype.card (I j)
  choose C E L cgood egood lgood basis using fun j =>
    bandChooseCandidateBasis S hs (B j) (regular j) (indep j) total
  let C₀ := 2+∑ j, C j
  let L₀ := 2+∑ j, L j
  let Q : ℝ := 1+∑ j, (E j)⁻¹
  have cp (j : J) : 0 ≤ C j := zero_le_one.trans (cgood j).le
  have lp (j : J) : 0 ≤ L j := zero_le_one.trans (lgood j).le
  have qp (j : J) : 0 ≤ (E j)⁻¹ := inv_nonneg.mpr (egood j).le
  have qo : 0 < Q := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => qp j)
  let η := Q⁻¹
  have cAll (j : J) : C j ≤ C₀ :=
    (single_le_sum (fun j _ => cp j) (mem_univ j)).trans (le_add_of_nonneg_left (by norm_num))
  have lAll (j : J) : L j ≤ L₀ :=
    (single_le_sum (fun j _ => lp j) (mem_univ j)).trans (le_add_of_nonneg_left (by norm_num))
  have eAll (j : J) : η ≤ E j := by
    have big : (E j)⁻¹ ≤ Q := (single_le_sum (fun j _ => qp j) (mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
    simpa [η] using (inv_le_inv₀ qo (inv_pos.mpr (egood j))).mpr big
  refine ⟨C₀,η,L₀,?_,inv_pos.mpr qo,?_,?_⟩
  · dsimp [C₀]
    linarith [sum_nonneg (fun j _ => cp j) (s := (univ : Finset J))]
  · dsimp [L₀]
    linarith [sum_nonneg (fun j _ => lp j) (s := (univ : Finset J))]
  intro t large centres size
  let point (e : S →₀ ℕ) (p : S) : ℝ := (e p : ℝ)/Real.log t
  let rows (a : ∀ j : J, Fin (Fintype.card (I j)) → S →₀ ℕ) (j : J) (v : Fin (Fintype.card (I j)))
      (i : I j) := coeff (a j v) (B j i)
  have nonneg : 0 ≤ t := (show 0 ≤ L₀ by
    dsimp [L₀]
    linarith [sum_nonneg (fun j _ => lp j) (s := (univ : Finset J))]).trans large
  have construct (slots : Finset J) : ∃ a : ∀ j : J, Fin (Fintype.card (I j)) → S →₀ ℕ,
      (∀ j ∈ slots, ∀ v, t ≤ (index S (a j v) : ℝ) ∧ (index S (a j v) : ℝ) ≤ C₀*t ∧
        ∀ c ∈ centres, η ≤ ‖point (a j v)-c‖) ∧
      (∀ j ∈ slots, LinearIndependent K (rows a j)) ∧
      (∀ j ∈ slots, Submodule.span K (Set.range (rows a j)) = ⊤) ∧
      (∀ j ∈ slots, ∀ k ∈ slots, j ≠ k → ∀ v w, η ≤ ‖point (a j v)-point (a k w)‖) := by
    induction slots using Finset.induction_on with
    | empty => exact ⟨fun _ _ => 0,by simp⟩
    | insert j slots hj ih =>
      obtain ⟨a,atBand,ind,sp,dist⟩ := ih
      let used (k : J) : Finset (S → ℝ) := univ.image (fun v => point (a k v))
      let excluded := centres ∪ slots.biUnion used
      have cap : excluded.card ≤ total := by
        calc
          _ ≤ centres.card+(slots.biUnion used).card := card_union_le _ _
          _ ≤ F+∑ k ∈ slots, (used k).card := Nat.add_le_add size card_biUnion_le
          _ ≤ F+∑ k ∈ slots, Fintype.card (I k) := Nat.add_le_add_left
            (sum_le_sum (fun k _ => (card_image_le).trans_eq (by simp))) _
          _ ≤ total := Nat.add_le_add_left
            (sum_le_sum_of_subset_of_nonneg (subset_univ slots) (fun k _ _ => Nat.zero_le _)) _
      obtain ⟨b,hb,ib,sb⟩ := basis j t ((lAll j).trans large) excluded cap
      let a' := Function.update a j b
      have neOld {k : J} (hk : k ∈ slots) : k ≠ j := fun eq => hj (eq ▸ hk)
      refine ⟨a',?_,?_,?_,?_⟩
      · intro k hk v
        rcases mem_insert.mp hk with eq|hk
        · subst k
          simp only [a',Function.update_self]
          exact ⟨(hb v).1,(hb v).2.1.trans (mul_le_mul_of_nonneg_right (cAll j) nonneg),
            fun c hc => (eAll j).trans ((hb v).2.2 c (mem_union_left _ hc))⟩
        · simp only [a',Function.update_of_ne (neOld hk)]
          exact atBand k hk v
      · intro k hk
        rcases mem_insert.mp hk with eq|hk
        · subst k
          simpa [rows,a'] using ib
        · simpa [rows,a',Function.update_of_ne (neOld hk)] using ind k hk
      · intro k hk
        rcases mem_insert.mp hk with eq|hk
        · subst k
          simpa [rows,a'] using sb
        · simpa [rows,a',Function.update_of_ne (neOld hk)] using sp k hk
      · intro k hk l hl ne v w
        rcases mem_insert.mp hk with eq|hk
        · subst k
          have hl := mem_of_mem_insert_of_ne hl ne.symm
          simp only [a',Function.update_self,Function.update_of_ne ne.symm]
          exact (eAll j).trans ((hb v).2.2 _ (mem_union_right _ (mem_biUnion.mpr
            ⟨l,hl,mem_image.mpr ⟨w,mem_univ _,rfl⟩⟩)))
        · rcases mem_insert.mp hl with eq|hl
          · subst l
            simp only [a',Function.update_of_ne ne,Function.update_self]
            rw [norm_sub_rev]
            exact (eAll j).trans ((hb w).2.2 _ (mem_union_right _ (mem_biUnion.mpr
              ⟨k,hk,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩)))
          · simp only [a',Function.update_of_ne (neOld hk),
                Function.update_of_ne (neOld hl)]
            exact dist k hk l hl ne v w
  obtain ⟨a,bnd,li,sp,cross⟩ := construct univ
  exact ⟨a,fun j => bnd j (mem_univ j),fun j => li j (mem_univ j),fun j => sp j (mem_univ j),
    fun j k => cross j (mem_univ j) k (mem_univ k)⟩

end ArticleI.Manuscript
