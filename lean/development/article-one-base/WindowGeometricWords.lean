import WindowReadWords
import WindowAssignmentUnique

/-! Read geometric ownership from the actual tagged cover, and
translate the arithmetic isolation equations into the signed count. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
set_option maxHeartbeats 1500000
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} (a : I → S →₀ ℕ)
variable (δ mesh : ℝ)

def taggedSlotSpec (u : I → ℕ) (regular : Finset I) :
    SlotSpec I (WindowBoxTag S G I) (windowBoxPositions S G a δ mesh) where
  target i := u i * index S (a i)
  regular i := i ∈ regular
  near i k := ∃ p : S, k.val = windowNearEmbedding S G i p

theorem taggedSlotSpec_separate (u : I → ℕ) (regular : Finset I) (i j k)
    (l : (taggedSlotSpec (G := G) a δ mesh u regular).near i k)
    (r : (taggedSlotSpec (G := G) a δ mesh u regular).near j k) : i = j := by
  obtain ⟨p,hp⟩ := l
  obtain ⟨q,hq⟩ := r
  exact windowNearOwner (hp.symm.trans hq)

theorem taggedSlotSpec_avoidSmall (u : I → ℕ) (regular : Finset I) (i k)
    (l : (taggedSlotSpec (G := G) a δ mesh u regular).near i k) :
    k.val ∉ windowSmallPositions S G a δ mesh := by
  obtain ⟨p,hp⟩ := l
  change k.val ∉ (windowBoxPositions S G a δ mesh).filter isSmallWindowBox
  rw [hp]
  exact fun hk => (mem_filter.mp hk).2

/-- Extend exponents by zero at positions absent from the catalogue.
The labels, including distinct equal-sized positions, are preserved. -/
def extendFilter (f : windowBoxPositions S G a δ mesh → ℕ) (k : WindowBoxTag S G I) : ℕ :=
  if hk : k ∈ windowBoxPositions S G a δ mesh then f ⟨k,hk⟩ else 0

@[simp] theorem extendFilter_on (f : windowBoxPositions S G a δ mesh → ℕ)
    (k : windowBoxPositions S G a δ mesh) :
    extendFilter a δ mesh f k.val = f k := by simp [extendFilter,k.property]

theorem sum_extendFilter (L : ℝ) (f : windowBoxPositions S G a δ mesh → ℕ) :
    (∑ k, extendFilter a δ mesh f k * windowBoxSize S a L δ mesh k) =
      ∑ k : windowBoxPositions S G a δ mesh, f k * windowBoxSize S a L δ mesh k.val := by
  let positions := windowBoxPositions S G a δ mesh
  have off (k : WindowBoxTag S G I) (hk : k ∈ univ) (notmem : k ∉ positions) :
      extendFilter a δ mesh f k * windowBoxSize S a L δ mesh k = 0 := by
    simp [extendFilter,show k ∉ windowBoxPositions S G a δ mesh from notmem]
  rw [← sum_subset (subset_univ positions) off,← sum_attach positions]
  apply sum_congr (by ext; simp)
  intro k _
  rw [extendFilter_on]

variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N n : ℕ} {L C₁ : ℝ} {K₀ : ℕ}
variable {P : WindowBoxTag S G I → Polynomial ℤ}
variable {data : ∀ p : Outer e m N, CappedOuter e p (windowBoxPositions S G a δ mesh)
    (windowSmallPositions S G a δ mesh) (windowBoxSize S a L δ mesh) P}
variable (t : ActualWord data n)

def ActualWord.occurrence (i : copies m)
    (sm : (dilateAt e t.1 i).primeFactors ⊆ S)
    (cs : (seedAt e t.1 i).conductor.primeFactors ⊆ S) : WindowOccurrence S where
  label := seedAt e t.1 i
  t := t.2.val.seed i
  s := dilateAt e t.1 i
  positive := by
    apply Nat.pos_of_ne_zero
    intro z
    apply t.2.val.nonzeroSeed i
    rw [z,PowerSeries.coeff_zero_eq_constantCoeff_apply,(seedAt e t.1 i).allowed.1]
  dilationPositive := dilateAt_pos (e := e) (p := t.1) i
  smooth := sm
  conductorSmooth := cs
  coefficient := t.2.val.nonzeroSeed i

def ActualWord.arithmetic (u : I → ℕ) (h : ℤ) :
    WindowDegrees I (MixedCopy m) (WindowBoxTag S G I) (RayCopy m) where
  target i := u i*index S (a i)
  mixed j := t.2.val.seed (mixedLabel m j) * dilateAt e t.1 (mixedLabel m j)
  shift k := extendFilter a δ mesh t.2.val.shift k * windowBoxSize S a L δ mesh k
  ray j := t.2.val.seed (rayLabel m j) * dilateAt e t.1 (rayLabel m j)
  offset := h

theorem ActualWord.signedArithmeticZero (u : I → ℕ) (h : ℤ)
    (eq : (n:ℤ) = ((∑ i, u i * index S (a i) : ℕ):ℤ) + h) :
    ∑ i ∈ (t.arithmetic a δ mesh u h).active, (t.arithmetic a δ mesh u h).signed i = 0 := by
  rw [WindowDegrees.signed_sum]
  have total := t.2.val.degree
  rw [← sum_extendFilter a δ mesh L t.2.val.shift,
    sum_splitCopies m (fun i => t.2.val.seed i * dilateAt e t.1 i)] at total
  have castTotal : (∑ k, ((extendFilter a δ mesh t.2.val.shift k *
        windowBoxSize S a L δ mesh k : ℕ) : ℤ)) +
      ((∑ j : MixedCopy m, ((t.2.val.seed (mixedLabel m j) *
        dilateAt e t.1 (mixedLabel m j) : ℕ) : ℤ)) +
      ∑ j : RayCopy m, ((t.2.val.seed (rayLabel m j) *
        dilateAt e t.1 (rayLabel m j) : ℕ) : ℤ)) = n := by exact_mod_cast total
  simp only [ActualWord.arithmetic]
  simp only [Nat.cast_sum,Nat.cast_mul] at eq castTotal ⊢
  linarith

/-- Read the matching supplied by arithmetic for an actual term.
A nonzero filter shift is attached to its geometric owner, whether
or not other boxes happen to have the same size. -/
theorem matching_of_isolated
    (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (u : I → ℕ) (regular : Finset I) (h : ℕ)
    (t : ActualWord data ((∑ i, u i * index S (a i)) + h))
    (sm : ∀ i : copies m, (dilateAt e t.1 i).primeFactors ⊆ S)
    (cs : ∀ i : copies m, (seedAt e t.1 i).conductor.primeFactors ⊆ S)
    (isolated : (t.arithmetic a δ mesh u (h:ℤ)).Isolated (a := a) u
      (fun j => ActualWord.occurrence a δ mesh t (mixedLabel m j) (sm _) (cs _)) regular) :
    Nonempty (t.Matching (taggedSlotSpec (G := G) a δ mesh u regular)) := by
  let spec := taggedSlotSpec (G := G) a δ mesh u regular
  let w := t.arithmetic a δ mesh u (h:ℤ)
  let positions := windowBoxPositions S G a δ mesh
  obtain ⟨pair,reg,other,_,none,ray⟩ := isolated
  have within (i k) (hk : k ∈ pair.used i) : k ∈ positions := by
    by_contra absent
    have hz : w.shift k = 0 := by
      change extendFilter a δ mesh t.2.val.shift k * _ = 0
      simp [extendFilter,show k ∉ windowBoxPositions S G a δ mesh from absent]
    exact (pair.activeShift i k hk).ne' hz
  have belongs (i k) (hk : k ∈ pair.used i) :
      ∃ p : S, k = windowNearEmbedding S G i p := by
    by_cases hi : i ∈ regular
    · obtain ⟨_,T,eq,_,_⟩ := reg i hi
      rw [← eq] at hk
      obtain ⟨p,_,rfl⟩ := mem_map.mp hk
      exact ⟨p,rfl⟩
    · have eq := (other i hi).2.1
      rw [eq] at hk
      exact (notMem_empty k hk).elim
  have ownership (i : I) (k : positions) (hnear : spec.near i k) (no : k.val ∉ pair.used i) :
      w.shift k.val = 0 := by
    apply none k.val
    intro j inJ
    have hj : spec.near j k := belongs j k.val inJ
    exact no ((taggedSlotSpec_separate a δ mesh u regular i j k hnear hj).symm ▸ inJ)
  have cut (i : I) :
      (∑ k : positions, t.cutShift spec i k * windowBoxSize S a L δ mesh k.val) =
        ∑ k ∈ pair.used i, w.shift k := by
    have display (k : positions) : t.cutShift spec i k * windowBoxSize S a L δ mesh k.val =
        if k.val ∈ pair.used i then w.shift k.val else 0 := by
      by_cases used : k.val ∈ pair.used i
      · have near : spec.near i k := belongs i k.val used
        simp [ActualWord.cutShift,near,used,w,ActualWord.arithmetic,extendFilter_on]
      · rw [if_neg used]
        unfold ActualWord.cutShift
        split
        next near =>
          have z := ownership i k near used
          simpa only [w,ActualWord.arithmetic,extendFilter_on] using z
        next => simp
    rw [sum_congr rfl (fun k _ => display k),← sum_filter]
    symm
    calc
      _ = ∑ k ∈ positions with k ∈ pair.used i, w.shift k := by
        apply sum_congr
        · ext k
          exact ⟨fun h => mem_filter.mpr ⟨within i k h,h⟩,fun h => (mem_filter.mp h).2⟩
        · intro _ _; rfl
      _ = _ := by
        rw [sum_filter,sum_filter]
        rw [← sum_attach positions (fun k => if k ∈ pair.used i then w.shift k else 0)]
        exact sum_congr (by ext k; simp) (fun _ _ => rfl)
  exact ⟨
    { copy := pair.copy
      block := fun i => by
        rw [cut i]
        exact (pair.block i).symm
      typeOf := fun i => by
        constructor
        · intro hi
          exact (reg i hi).1
        · intro ne
          by_contra no
          exact ne (other i no).1
      exterior := fun i hi k hk dv => by
        obtain ⟨_,T,tags,present,form⟩ := reg i hi
        let j := mixedLabel m (pair.copy i)
        let f := (seedAt e t.1 j).conductor
        let E (p : S) := extendFilter a δ mesh t.2.val.shift (windowNearEmbedding S G i p)
        have A : (∑ k ∈ pair.used i, w.shift k) =
            ∑ p ∈ T, E p*nearWindowBox S (a i) p (windowPadding S L δ) := by
          rw [← tags,sum_map]
          rfl
        have room : ∑ p ∈ T, E p*nearWindowBox S (a i) p (windowPadding S L δ) <
            u i * index S (a i) := by
          rw [← A,show u i*index S (a i) = w.target i from rfl,pair.block]
          apply Nat.lt_add_of_pos_left
          exact Nat.mul_pos (ActualWord.occurrence a δ mesh t j (sm j) (cs j)).positive (dilateAt_pos j)
        have inv := inverseWindowSlot S hs (a i) (windowPadding S L δ) E T f (u i)
          (seedAt e t.1 j).conductor_pos present room
        have factor : index S (a i) ∣ f * dilateAt e t.1 j := by
          rw [show dilateAt e t.1 j = index S (a i)/(∏ p ∈ T, p.val) from form.1]
          exact inv.2.2.2.2.1
        exact cover.targetNotDivides k hk i (factor.trans dv)
      unused := fun k no => by
        have zero := none k.val (fun j hj => no j (belongs j k.val hj))
        change extendFilter a δ mesh t.2.val.shift k.val * _ = 0 at zero
        rw [extendFilter_on] at zero
        exact (Nat.mul_eq_zero.mp zero).resolve_right (cover.positive k.val k.property).ne'
      ray := by
        change (h:ℤ) = ((∑ j : RayCopy m, t.2.val.seed (rayLabel m j) *
          dilateAt e t.1 (rayLabel m j) : ℕ):ℤ) at ray
        exact_mod_cast ray.symm }⟩

end ArticleI.Manuscript.WindowRawArrays
