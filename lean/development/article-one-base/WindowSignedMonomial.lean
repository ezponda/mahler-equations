import WindowRestoreWeights
import WindowReadWords
import WindowIndexSum
import WindowRayWordCoefficient

/-! Signed window identity for the actual labelled monomial.
The same restoration proves both that every read word is counted
and that a retained term has at most one restored word. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y I π : Type} {g : X ⊕ Y → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (s : SlotSpec I π positions) [Fintype I] {h : ℕ}

variable (data : ∀ p : Outer e m N, CappedOuter e p positions small H P)

instance actualWordFintype (n : ℕ) [Fact (∀ k : positions, 0 < H k.val)] :
    Fintype (ActualWord data n) := by
  unfold ActualWord
  infer_instance

abbrev Words := RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h

variable (a b : Words (e := e) (m := m) (N := N) (H := H) (P := P) s (h := h))

/-- Equal smooth dilation indices force the same slot. The test
does not identify two distinct operator labels at equal degree. -/
def SlotDilationSeparates : Prop :=
  ∀ (i i' : MixedCopy m) (j k : I)
    (x : SlotWord (e := e) (N := N) (H := H) (P := P) s j i)
    (y : SlotWord (e := e) (N := N) (H := H) (P := P) s k i'),
    copyDilation (mixedLabel m i) x.val.1 =
      copyDilation (mixedLabel m i') y.val.1 → j = k

omit [Fintype I] in
theorem RestoredWord.copy_eq_of_tags_eq
    (sep : SlotDilationSeparates (e := e) (m := m) (N := N) (H := H) (P := P) s)
    (same : a.tags s = b.tags s) : a.1.1 = b.1.1 := by
  apply Equiv.ext
  intro j
  let k := b.1.1.symm (a.1.1 j)
  have copyEq : b.1.1 k = a.1.1 j := b.1.1.apply_symm_apply _
  have eqDilation : dilateAt e (a.tags s) (mixedLabel m (a.1.1 j)) =
      dilateAt e (b.tags s) (mixedLabel m (b.1.1 k)) := by rw [same,copyEq]
  rw [a.seedDilation_mixed s,b.seedDilation_mixed s] at eqDilation
  have eq : j = k := sep _ _ j k (a.1.2 j) (b.1.2 k) eqDilation
  exact copyEq.symm.trans (congrArg b.1.1 eq.symm)

theorem RestoredWord.ext_reads
    (slotSep : SlotDilationSeparates (e := e) (m := m) (N := N) (H := H) (P := P) s)
    (separate : ∀ j k (q : positions), s.near j q → s.near k q → j = k)
    (tag : a.tags s = b.tags s)
    (seed : a.seedIndex s = b.seedIndex s)
    (shift : a.filterIndex s = b.filterIndex s) : a = b := by
  have σ := a.copy_eq_of_tags_eq s b slotSep tag
  have rays : a.2 = b.2 := by
    apply Subtype.ext
    funext j
    apply Prod.ext
    · apply Subtype.ext
      rw [← a.tag_ray s j,← b.tag_ray s j,tag]
    · apply Fin.ext
      rw [← a.seedIndex_ray s j,← b.seedIndex_ray s j,seed]
  apply Prod.ext _ rays
  revert tag seed shift
  rcases a with ⟨⟨σ₁,x⟩,rayA⟩
  rcases b with ⟨⟨σ₂,y⟩,rayB⟩
  change σ₁ = σ₂ at σ
  subst σ₂
  intro tag seed shift
  let a' : Words (e := e) (m := m) (N := N) (H := H) (P := P) s (h := h) := ⟨⟨σ₁,x⟩,rayA⟩
  let b' : Words (e := e) (m := m) (N := N) (H := H) (P := P) s (h := h) := ⟨⟨σ₁,y⟩,rayB⟩
  have eq : x = y := by
    funext j
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have eq := congrArg (fun p : Outer e m N => chooseTag e p (mixedLabel m (σ₁ j))) tag
      change chooseTag e (a'.tags s) (mixedLabel m (a'.1.1 j)) =
        chooseTag e (b'.tags s) (mixedLabel m (b'.1.1 j)) at eq
      rwa [a'.tag_mixed s j,b'.tag_mixed s j] at eq
    · apply Prod.ext
      · apply Fin.ext
        have eq := congrFun seed (mixedLabel m (σ₁ j))
        change a'.seedIndex s (mixedLabel m (a'.1.1 j)) =
          b'.seedIndex s (mixedLabel m (b'.1.1 j)) at eq
        rwa [a'.seedIndex_mixed s j,b'.seedIndex_mixed s j] at eq
      · funext k
        apply Fin.ext
        by_cases has : s.near j k
        · have eq := congrFun shift k
          change a'.filterIndex s k = b'.filterIndex s k at eq
          rwa [a'.filterIndex_on s j k has separate,b'.filterIndex_on s j k has separate] at eq
        · rw [(x j).property.off k has,(y j).property.off k has]
  subst y
  rfl

variable (separate : ∀ j k (q : positions), s.near j q → s.near k q → j = k)
variable (nearSmall : ∀ j k, s.near j k → k.val ∉ small)
variable (size : ∀ k : positions, h ≤ H k.val*((P k.val).natDegree))
variable (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0)
variable (cover : ∀ a : Words (e := e) (m := m) (N := N) (H := H) (P := P) s (h := h),
  ∀ j : RayCopy m, copySeed (rayLabel m j) (a.2.val j).1 ≠ .impulse →
    ∃ k ∈ positions ∩ small,
      (copySeed (rayLabel m j) (a.2.val j).1).conductor *
        copyDilation (rayLabel m j) (a.2.val j).1 ∣ H k)

def restoredEquiv
    (slotSep : SlotDilationSeparates (e := e) (m := m) (N := N) (H := H) (P := P) s)
    (matching : ∀ t : ActualWord data ((∑ j, s.target j)+h), Nonempty (t.Matching s)) :
    Words (e := e) (m := m) (N := N) (H := H) (P := P) s (h := h) ≃
      ActualWord data ((∑ j, s.target j)+h) :=
  Equiv.ofBijective (fun a => a.restore s data separate nearSmall size constant (cover a)) (by
    constructor
    · intro a b eq
      exact a.ext_reads s b slotSep separate (congrArg Sigma.fst eq)
        (congrArg (fun t => t.2.val.seed) eq) (congrArg (fun t => t.2.val.shift) eq)
    · intro t
      obtain ⟨q⟩ := matching t
      refine ⟨q.read s t constant, ActualWord.ext_indices s ?_ ?_ ?_⟩
      · exact q.readTag s t constant
      · exact funext (q.readSeed s t constant)
      · exact funext (q.readShift s t constant separate))

include separate nearSmall size constant cover in
theorem sum_actualWeight
    (slotSep : SlotDilationSeparates (e := e) (m := m) (N := N) (H := H) (P := P) s)
    (matching : ∀ t : ActualWord data ((∑ j, s.target j)+h), Nonempty (t.Matching s))
    [pos : Fact (∀ k : positions, 0 < H k.val)] :
    (∑ t : ActualWord data ((∑ j, s.target j)+h), t.weight) =
      (combinedWindowFilter positions H P).coeff 0 *
        polarizedMonomial (e := e) (m := m) (N := N) (H := H) (P := P) s *
        ∑ t : RayWord (e := e) (m := m) (N := N) h, t.weight := by
  let equiv := restoredEquiv s data separate nearSmall size constant cover slotSep matching
  rw [← Equiv.sum_comp equiv]
  have read (a : Words (e := e) (m := m) (N := N) (H := H) (P := P) s (h := h)) :
      (equiv a).weight = (combinedWindowFilter positions H P).coeff 0 * a.weight s :=
    a.restore_weight s data separate nearSmall size constant (fun k hk => pos.out ⟨k,hk⟩) (cover a)
  simp_rw [read,← mul_sum,sum_restoredWeight]
  rw [mul_assoc]

end ArticleI.Manuscript.WindowRawArrays
