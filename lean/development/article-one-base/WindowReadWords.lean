import WindowRestoreTerms

/-! Read back slot choices from one actual retained term. The inverse
uses the original operator, seed and filter labels. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y I π : Type} {g : X ⊕ Y → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}
variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (s : SlotSpec I π positions) [Fintype I] {h : ℕ}
variable {data : ∀ p : Outer e m N, CappedOuter e p positions small H P}
variable (t : ActualWord data ((∑ j, s.target j) + h))

def ActualWord.cutShift (j : I) (k : positions) : ℕ :=
  if s.near j k then t.2.val.shift k else 0

/-- Arithmetic supplies this matching for the actual retained term.
The ray condition is its exact residual degree. -/
structure ActualWord.Matching where
  copy : I ≃ MixedCopy m
  block : ∀ j, t.2.val.seed (mixedLabel m (copy j)) *
      dilateAt e t.1 (mixedLabel m (copy j)) +
      (∑ k : positions, t.cutShift s j k * H k.val) = s.target j
  typeOf : ∀ j, s.regular j ↔ seedAt e t.1 (mixedLabel m (copy j)) ≠ .impulse
  exterior : ∀ j, s.regular j → ∀ k ∈ positions, ¬
    (seedAt e t.1 (mixedLabel m (copy j))).conductor *
      dilateAt e t.1 (mixedLabel m (copy j)) ∣ H k
  unused : ∀ k, (∀ j, ¬s.near j k) → t.2.val.shift k = 0
  ray : ∑ j : RayCopy m, t.2.val.seed (rayLabel m j) * dilateAt e t.1 (rayLabel m j) = h

variable (q : t.Matching s)

def ActualWord.Matching.readSlot (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0) (j : I) :
    SlotWord (e := e) (N := N) (H := H) (P := P) s j (q.copy j) := by
  let i := mixedLabel m (q.copy j)
  let tag : CopyTag (e := e) (N := N) i :=
    ⟨chooseTag e t.1 i,chooseTag_mem e m N t.1 i⟩
  have ts : t.2.val.seed i < s.target j + 1 := by
    have le := Nat.le_mul_of_pos_right (t.2.val.seed i) (dilateAt_pos (e := e) (p := t.1) i)
    exact Nat.lt_succ_of_le (le.trans ((Nat.le_add_right _ _).trans_eq (q.block j)))
  have sf (k : positions) : t.cutShift s j k < (P k.val).natDegree+1 := by
    unfold ActualWord.cutShift
    split
    · exact Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_ne_zero (t.2.val.nonzeroBox k)))
    · omega
  refine ⟨⟨tag,⟨t.2.val.seed i,ts⟩,fun k => ⟨t.cutShift s j k,sf k⟩⟩,?_⟩
  refine ⟨t.2.property i,t.2.val.nonzeroSeed i,?_,?_,q.block j,q.typeOf j,q.exterior j⟩
  · intro k
    change (P k.val).coeff (t.cutShift s j k) ≠ 0
    by_cases hk : s.near j k
    · simpa only [ActualWord.cutShift,if_pos hk] using t.2.val.nonzeroBox k
    · have const : (P k.val).coeff 0 ≠ 0 := by
        exact constant k.val k.property
      simpa only [ActualWord.cutShift,if_neg hk] using const
  · intro k hk
    simp [ActualWord.cutShift,hk]

def ActualWord.Matching.readRay : RayWord (e := e) (m := m) (N := N) h := by
  have range (j : RayCopy m) : t.2.val.seed (rayLabel m j) < h+1 := by
    have pos := dilateAt_pos (e := e) (p := t.1) (rayLabel m j)
    have le := Nat.le_mul_of_pos_right (t.2.val.seed (rayLabel m j)) pos
    have term : t.2.val.seed (rayLabel m j) * dilateAt e t.1 (rayLabel m j) ≤ h := by
      have bound := single_le_sum (s := (univ : Finset (RayCopy m)))
        (f := fun i => t.2.val.seed (rayLabel m i) * dilateAt e t.1 (rayLabel m i))
        (fun _ _ => Nat.zero_le _) (mem_univ j)
      exact bound.trans_eq q.ray
    exact Nat.lt_succ_of_le (le.trans term)
  refine ⟨fun j => ⟨⟨chooseTag e t.1 (rayLabel m j),chooseTag_mem e m N t.1 (rayLabel m j)⟩,
    ⟨t.2.val.seed (rayLabel m j),range j⟩⟩,
    ⟨fun j => t.2.property (rayLabel m j),fun j => t.2.val.nonzeroSeed (rayLabel m j),q.ray⟩⟩

def ActualWord.Matching.read (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0) :
    RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h :=
  (⟨q.copy,q.readSlot s t constant⟩, q.readRay s t)

theorem ActualWord.Matching.readTag (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0) :
    (q.read s t constant).tags s = t.1 := by
  apply (outerEquiv e m N).injective
  funext i
  apply Subtype.ext
  obtain ⟨i,rfl⟩ := (splitCopies m).surjective i
  cases i with
  | inl j =>
    have eq : splitCopies m (.inl j) = mixedLabel m (q.copy (q.copy.symm j)) := by simp [splitCopies]
    rw [eq]
    change chooseTag e ((q.read s t constant).tags s) (mixedLabel m (q.copy (q.copy.symm j))) = _
    rw [show q.copy = (q.read s t constant).1.1 from rfl,(q.read s t constant).tag_mixed s]
    rfl
  | inr j =>
    change chooseTag e ((q.read s t constant).tags s) (rayLabel m j) = _
    rw [(q.read s t constant).tag_ray s]
    rfl

theorem ActualWord.Matching.readSeed (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0)
    (i : copies m) : (q.read s t constant).seedIndex s i = t.2.val.seed i := by
  obtain ⟨i,rfl⟩ := (splitCopies m).surjective i
  cases i with
  | inl j =>
    have eq : splitCopies m (.inl j) = mixedLabel m (q.copy (q.copy.symm j)) := by simp [splitCopies]
    rw [eq]
    change (q.read s t constant).seedIndex s (mixedLabel m (q.copy (q.copy.symm j))) = _
    rw [show q.copy = (q.read s t constant).1.1 from rfl,(q.read s t constant).seedIndex_mixed s]
    rfl
  | inr j =>
    change (q.read s t constant).seedIndex s (rayLabel m j) = _
    rw [(q.read s t constant).seedIndex_ray s]
    rfl

theorem ActualWord.Matching.readShift (constant : ∀ k ∈ positions, (P k).coeff 0 ≠ 0)
    (separate : ∀ j k (a : positions), s.near j a → s.near k a → j = k) (k : positions) :
    (q.read s t constant).filterIndex s k = t.2.val.shift k := by
  by_cases hn : ∃ j, s.near j k
  · obtain ⟨j,hj⟩ := hn
    rw [(q.read s t constant).filterIndex_on s j k hj separate]
    exact if_pos hj
  · have off : ∀ j, ¬s.near j k := fun j hj => hn ⟨j,hj⟩
    rw [(q.read s t constant).filterIndex_off s k off,q.unused k off]

theorem ActualWord.ext_indices
    {t r : ActualWord data ((∑ j, s.target j)+h)}
    (tag : t.1 = r.1) (seed : t.2.val.seed = r.2.val.seed) (shift : t.2.val.shift = r.2.val.shift) :
    t = r := by
  rcases t with ⟨p,⟨⟨st,sh,dt,ct,nb,ns⟩,nz⟩⟩
  rcases r with ⟨p',⟨⟨st',sh',dt',ct',nb',ns'⟩,nz'⟩⟩
  dsimp only at tag seed shift
  subst p'
  subst st'
  subst sh'
  rfl

end ArticleI.Manuscript.WindowRawArrays
