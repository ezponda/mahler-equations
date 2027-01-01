import WindowGeometricSlots

/-! Impulse rows read their coefficient at the original smooth
target. Near filter positions are strictly above that target. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients
set_option maxHeartbeats 5000000

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ} {P : WindowBoxTag S G I → Polynomial ℤ}

theorem impulseRowRead
    (cover : TaggedCoverAt S G a L δ mesh C₁ K₀) (u : I → ℕ) (regular : Finset I)
    (j : I) (i : MixedCopy m) (hj : j ∉ regular) (one : u j = 1)
    (l : IntegralSeedLabel) (fixed : ∀ t : CopyTag (e := e) (N := N) (mixedLabel m i),
      copySeed (mixedLabel m i) t = l)
    (tag : CopyTag (e := e) (N := N) (mixedLabel m i))
    (dilation : copyDilation (mixedLabel m i) tag = index S (a j))
    (inj : Function.Injective (copyDilation (e := e) (N := N) (mixedLabel m i)))
    (constant : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).coeff 0 ≠ 0) :
    rowEntry (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P)
      (taggedSlotSpec (G := G) a δ mesh u regular) j i =
        if l = .impulse then copyScalar (mixedLabel m i) tag else 0 := by
  let positions := windowBoxPositions S G a δ mesh
  let H := windowBoxSize (J := G) S a L δ mesh
  let s := taggedSlotSpec (G := G) a δ mesh u regular
  let V := SlotWord (e := e) (N := N) (H := H) (P := P) s j i
  have typ (v : V) : l = .impulse := by
    by_contra hl
    have ne := fun eq => hl ((fixed v.val.1).symm.trans eq)
    exact hj (v.property.typeOf.mpr ne)
  by_cases hl : l = .impulse
  · rw [if_pos hl]
    have seedDegreeOne (v : V) : v.val.2.1.val = 1 := by
      have nz := v.property.seed
      rw [fixed,hl,IntegralSeedLabel.impulseCoefficients] at nz
      by_contra neq
      exact nz (if_neg neq)
    have hQ : s.target j = index S (a j) := by change u j * _ = _; rw [one,one_mul]
    have off (v : V) (q : positions) : (v.val.2.2 q).val = 0 := by
      by_cases h : s.near j q
      · obtain ⟨p,hp⟩ := h
        have qp := q.property
        change q.val ∈ windowBoxPositions S G a δ mesh at qp
        have present : 0 < a j p := by
          rw [hp,windowBoxPositions] at qp
          exact (mem_filter.mp (inr_mem_disjSum.mp qp)).2
        have big : index S (a j) < H q.val := by
          have hr := (cover.nearSize j p present).1 j
          have hcast : ((index S (a j)):ℝ) < H q.val := hp ▸ hr
          exact_mod_cast hcast
        by_contra nz
        have qBound : H q.val ≤
            ∑ q' : positions, (v.val.2.2 q').val * H q'.val :=
          (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero nz)).trans
            (single_le_sum (f := fun q' : positions => (v.val.2.2 q').val * H q'.val)
              (fun _ _ => Nat.zero_le _) (mem_univ q))
        have bound := qBound.trans ((Nat.le_add_left _ _).trans_eq (v.property.degree.trans hQ))
        exact big.not_ge bound
      · exact v.property.off _ h
    have uniqueTag (v : V) : v.val.1 = tag := by
      have eq := v.property.degree
      simp only [seedDegreeOne v,one_mul,off v,zero_mul,sum_const_zero,add_zero,hQ] at eq
      exact inj (eq.trans dilation.symm)
    have uniq (v v' : V) : v = v' := by
      apply Subtype.ext
      apply Prod.ext ((uniqueTag v).trans (uniqueTag v').symm)
      apply Prod.ext (Fin.ext ((seedDegreeOne v).trans (seedDegreeOne v').symm))
      funext q
      exact Fin.ext ((off v q).trans (off v' q).symm)
    by_cases nonzero : copyScalar (mixedLabel m i) tag ≠ 0
    · have range : 1 < s.target j+1 := Nat.succ_lt_succ (by
        rw [hQ,← dilation]
        exact copyDilation_pos _ _)
      let chosen : V := ⟨⟨tag,⟨1,range⟩,fun q => 0⟩,⟨nonzero,by
          rw [fixed,hl,IntegralSeedLabel.impulseCoefficients,if_pos rfl]
          exact one_ne_zero,
        fun q => constant _ q.property,fun _ _ => rfl,by
          change 1*copyDilation (mixedLabel m i) tag + ∑ q : positions, 0*H q.val = _
          simp only [dilation,one_mul,zero_mul,sum_const_zero,add_zero,hQ],
        ⟨fun h => (hj h).elim,fun h => (h ((fixed tag).trans hl)).elim⟩,
        fun h => (hj h).elim⟩⟩
      have chosenWeight : SlotWord.weight (e := e) (m := m) (N := N) (P := P) (H := H)
          s (j := j) (i := i) chosen = copyScalar (mixedLabel m i) tag := by
        unfold SlotWord.weight
        change copyScalar (mixedLabel m i) tag * PowerSeries.coeff 1 (copySeed (mixedLabel m i) tag).series *
          (∏ q : positions, ((P q.val).coeff 0:K)/((P q.val).coeff 0:K)) = _
        have norm (q : positions) : ((P q.val).coeff 0:K)/((P q.val).coeff 0:K) = 1 :=
          div_self (by exact_mod_cast constant _ q.property)
        simp only [norm,prod_const_one,fixed,hl,IntegralSeedLabel.impulseCoefficients,ite_true,mul_one]
      unfold rowEntry
      have h := sum_eq_single_of_mem (s := (univ : Finset V))
        (f := fun v : V => SlotWord.weight (e := e) (m := m) (N := N) (P := P) (H := H)
          s (j := j) (i := i) v) chosen (mem_univ chosen) (fun w _ hn => (hn (uniq w chosen)).elim)
      refine Eq.trans ?_ (h.trans chosenWeight)
      apply sum_congr (by ext; simp)
      intro _ _
      rfl
    · have zero : copyScalar (mixedLabel m i) tag = 0 := not_ne_iff.mp nonzero
      rw [zero]
      exact sum_eq_zero fun (v : V) _ => (v.property.scalar ((congrArg (copyScalar (mixedLabel m i))
        (uniqueTag v)).trans zero)).elim
  · rw [if_neg hl]
    exact sum_eq_zero fun (v : V) _ => (hl (typ v)).elim

end ArticleI.Manuscript.WindowRawArrays
