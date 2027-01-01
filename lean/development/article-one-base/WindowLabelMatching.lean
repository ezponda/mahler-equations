import WindowBlockHeights
import WindowHeightMargins

/-! Arithmetic matching of the original labels in one retained term. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset Filter
open scoped Classical

inductive WindowTermLabel (J M H Y : Type)
  | target (j : J)
  | mixed (m : M)
  | shift (a : H)
  | ray (y : Y)
  | offset
  deriving DecidableEq, Fintype

variable {J M H Y : Type}

def WindowTermLabel.equivSum : WindowTermLabel J M H Y ≃ J ⊕ M ⊕ H ⊕ Y ⊕ Unit :=
    { toFun := fun i => match i with
        | .target j => .inl j
        | .mixed m => .inr (.inl m)
        | .shift a => .inr (.inr (.inl a))
        | .ray y => .inr (.inr (.inr (.inl y)))
        | .offset => .inr (.inr (.inr (.inr ())))
      invFun := fun i => match i with
        | .inl j => .target j
        | .inr (.inl m) => .mixed m
        | .inr (.inr (.inl a)) => .shift a
        | .inr (.inr (.inr (.inl y))) => .ray y
        | .inr (.inr (.inr (.inr ()))) => .offset
      left_inv := fun i => by cases i <;> rfl
      right_inv := by rintro (j|m|a|y|⟨⟩) <;> rfl }

/-- The degree equality is encoded before choosing a minimal partition. -/
structure WindowDegrees (J M H Y : Type) where
  target : J → ℕ
  mixed : M → ℕ
  shift : H → ℕ
  ray : Y → ℕ
  offset : ℤ

namespace WindowDegrees

def signed (w : WindowDegrees J M H Y) : WindowTermLabel J M H Y → ℤ
  | .target j => w.target j
  | .mixed m => -(w.mixed m : ℤ)
  | .shift a => -(w.shift a : ℤ)
  | .ray y => -(w.ray y : ℤ)
  | .offset => w.offset

variable [Fintype J] [Fintype M] [Fintype H] [Fintype Y]

def active (w : WindowDegrees J M H Y) : Finset (WindowTermLabel J M H Y) :=
  univ.filter (fun t => w.signed t ≠ 0)

def targetLabels : Finset (WindowTermLabel J M H Y) := univ.image WindowTermLabel.target
def mixedLabels : Finset (WindowTermLabel J M H Y) := univ.image WindowTermLabel.mixed
def shiftLabels : Finset (WindowTermLabel J M H Y) := univ.image WindowTermLabel.shift

def shiftsIn (T : Finset (WindowTermLabel J M H Y)) : Finset H :=
  univ.filter (fun a => WindowTermLabel.shift a ∈ T)

theorem signed_sum (w : WindowDegrees J M H Y) :
    (∑ i ∈ w.active, w.signed i) =
      (∑ j, (w.target j : ℤ)) - (∑ m, (w.mixed m : ℤ)) -
        (∑ a, (w.shift a : ℤ)) - (∑ y, (w.ray y : ℤ)) + w.offset := by
  classical
  have act : ∑ i ∈ w.active, w.signed i = ∑ i, w.signed i :=
    sum_subset (filter_subset _ _) (fun i _ h => by simpa [active] using h)
  rw [act,← Equiv.sum_comp WindowTermLabel.equivSum.symm w.signed]
  simp only [Fintype.sum_sum_type,WindowTermLabel.equivSum,Equiv.coe_fn_symm_mk, signed, sum_neg_distrib,
    Fintype.sum_unique]
  ring

/-- The canonical set of terms in an isolated target block. -/
def targetBlockLabels (j : J) (m : M) (U : Finset H) : Finset (WindowTermLabel J M H Y) :=
  insert (.target j) (insert (.mixed m) (U.image WindowTermLabel.shift))

/-- All information furnished by matching, in natural degrees and
with no summation over witnesses for block membership. -/
structure Match (w : WindowDegrees J M H Y) where
  copy : J ≃ M
  used : J → Finset H
  disjoint : (Set.univ : Set J).PairwiseDisjoint used
  minimal : ∀ j, MinimalZeroBlock w.signed (targetBlockLabels (Y := Y) j (copy j) (used j))
  block : ∀ j, w.target j = w.mixed (copy j) + ∑ a ∈ used j, w.shift a
  remainder : w.offset =
    ((∑ y, w.ray y) : ℕ) + ((∑ a ∈ (univ : Finset H) \ univ.biUnion used, w.shift a) : ℕ)
  activeShift : ∀ j a, a ∈ used j → 0 < w.shift a

omit [Fintype J] [Fintype M] [Fintype Y] in
/-- A minimal block containing a target and one mixed copy contains
only those labels and the shifts it uses. -/
private theorem windowBlockDegree (w : WindowDegrees J M H Y)
    (T : Finset (WindowTermLabel J M H Y)) (j : J) (m : M)
    (tj : WindowTermLabel.target j ∈ T) (tm : WindowTermLabel.mixed m ∈ T)
    (tg : ∀ k : J, WindowTermLabel.target k ∈ T → k = j)
    (mg : ∀ k : M, WindowTermLabel.mixed k ∈ T → k = m)
    (noRay : ∀ y : Y, WindowTermLabel.ray y ∉ T)
    (noOffset : WindowTermLabel.offset ∉ T) (eq : ∑ i ∈ T, w.signed i = 0) :
    (w.target j = w.mixed m + ∑ a ∈ shiftsIn T, w.shift a) ∧
      T = targetBlockLabels (Y := Y) j m (shiftsIn T) := by
  let f : H ↪ WindowTermLabel J M H Y := ⟨WindowTermLabel.shift,by intro a b h; cases h; rfl⟩
  have shape : T = insert (.target j) (insert (.mixed m) ((shiftsIn T).map f)) := by
    ext i
    cases i with
    | target k =>
      constructor
      · intro h
        rw [tg k h]
        exact mem_insert_self _ _
      · intro h
        rcases mem_insert.mp h with e|h
        · exact e.symm ▸ tj
        rcases mem_insert.mp h with e|h
        · cases e
        · obtain ⟨a,_,he⟩ := mem_map.mp h
          change WindowTermLabel.shift a = WindowTermLabel.target k at he
          cases he
    | mixed k =>
      constructor
      · intro h
        rw [mg k h]
        exact mem_insert_of_mem (mem_insert_self _ _)
      · intro h
        rcases mem_insert.mp h with e|h
        · cases e
        rcases mem_insert.mp h with e|h
        · exact e.symm ▸ tm
        · obtain ⟨a,_,he⟩ := mem_map.mp h
          change WindowTermLabel.shift a = WindowTermLabel.mixed k at he
          cases he
    | shift a =>
      constructor
      · intro h
        exact mem_insert_of_mem (mem_insert_of_mem (mem_map.mpr
          ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))
      · intro h
        have h₁ := (mem_insert.mp h).resolve_left (by simp)
        have h₂ := (mem_insert.mp h₁).resolve_left (by simp)
        obtain ⟨b,hb,he⟩ := mem_map.mp h₂
        change WindowTermLabel.shift b = WindowTermLabel.shift a at he
        cases he
        exact (mem_filter.mp hb).2
    | ray y => simp [noRay y,f]
    | offset => simp [noOffset,f]
  have tmNot : WindowTermLabel.mixed m ∉ (shiftsIn T).map f := by simp [f]
  have tjNot : WindowTermLabel.target j ∉ insert (.mixed m) ((shiftsIn T).map f) := by simp [f]
  rw [shape,sum_insert tjNot,sum_insert tmNot,sum_map] at eq
  change (w.target j : ℤ) + (-(w.mixed m : ℤ) + ∑ a ∈ shiftsIn T, -(w.shift a : ℤ)) = 0 at eq
  rw [sum_neg_distrib] at eq
  have h : (w.target j : ℤ) = ↑(w.mixed m + ∑ a ∈ shiftsIn T, w.shift a) := by
    push_cast
    linarith
  refine ⟨by exact_mod_cast h,?_⟩
  simpa only [targetBlockLabels,map_eq_image,show (⇑f) = WindowTermLabel.shift from rfl] using shape

/-- Once all competing heights are above the block bound, the
partition yields the exact target balance and a common leftover
equality on the original labels. -/
theorem matchOfHeights (w : WindowDegrees J M H Y)
    (targetPos : ∀ j, 0 < w.target j)
    (degree : Fintype.card M ≤ Fintype.card J)
    (zero : ∑ i ∈ w.active, w.signed i = 0)
    (bound : ℝ)
    (height : ∀ T ⊆ w.active, MinimalZeroBlock w.signed T → ∀ i ∈ T, ∀ j ∈ T,
      (bandRatioHeight (w.signed i) (w.signed j) : ℝ) ≤ bound)
    (targetSep : ∀ i j, i ≠ j →
      bound < (bandRatioHeight (w.target i) (w.target j) : ℝ))
    (raySep : ∀ j y, w.ray y ≠ 0 →
      bound < (bandRatioHeight (w.target j) (w.ray y) : ℝ))
    (offsetSep : ∀ j, w.offset ≠ 0 → bound < (bandRatioHeight (w.target j) w.offset : ℝ))
    (noShiftOnly : ∀ j (U : Finset H), (∀ a ∈ U, 0 < w.shift a) →
       w.target j ≠ ∑ a ∈ U, w.shift a) :
    Nonempty w.Match := by
  classical
  let it : J ↪ WindowTermLabel J M H Y :=
    ⟨WindowTermLabel.target,by intro a b h; cases h; rfl⟩
  let im : M ↪ WindowTermLabel J M H Y :=
    ⟨WindowTermLabel.mixed,by intro a b h; cases h; rfl⟩
  have tag : ∀ j, WindowTermLabel.target j ∈ targetLabels (J := J) (M := M) (H := H) (Y := Y) :=
    fun _ => mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have mix : ∀ m, WindowTermLabel.mixed m ∈ mixedLabels (J := J) (M := M) (H := H) (Y := Y) :=
    fun _ => mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have ts : targetLabels ⊆ w.active := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    change (w.target j : ℤ) ≠ 0
    exact_mod_cast (targetPos j).ne'
  have card : (mixedLabels (J := J) (M := M) (H := H) (Y := Y)).card ≤
      (targetLabels (J := J) (M := M) (H := H) (Y := Y)).card := by
    have e₁ : mixedLabels = (univ : Finset M).map im := (map_eq_image im univ).symm
    have e₂ : targetLabels = (univ : Finset J).map it := (map_eq_image it univ).symm
    simpa only [e₁,e₂,card_map,card_univ] using degree
  have excluded (i) (hi : i ∈ targetLabels) k (hk : k ∈ w.active) (ne : k ≠ i)
      (noM : k ∉ mixedLabels) (noH : k ∉ shiftLabels) :
      bound < (bandRatioHeight (w.signed i) (w.signed k) : ℝ) := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    cases k with
    | target l => exact targetSep j l (fun e => ne (by rw [e]))
    | mixed m => exact (noM (mix m)).elim
    | shift a => exact (noH (mem_image.mpr ⟨a,mem_univ _,rfl⟩)).elim
    | ray y =>
      have nz : w.ray y ≠ 0 := by simpa only [signed,neg_ne_zero,Nat.cast_ne_zero] using (mem_filter.mp hk).2
      simpa only [signed,bandRatioHeight_neg_right] using raySep j y nz
    | offset => exact offsetSep j (mem_filter.mp hk).2
  have shiftsOnly (i) (hi : i ∈ targetLabels) (T : Finset (WindowTermLabel J M H Y))
      (sub : T ⊆ shiftLabels) (_ : i ∉ T) :
      (∑ t ∈ T, w.signed t) ≠ -w.signed i := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    let f : H ↪ WindowTermLabel J M H Y :=
      ⟨WindowTermLabel.shift,by intro a b h; cases h; rfl⟩
    have e : (shiftsIn T).map f = T := by
      ext k
      constructor
      · rintro hk
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hk
        exact (mem_filter.mp ha).2
      · intro hk
        obtain ⟨a,_,rfl⟩ := mem_image.mp (sub hk)
        exact mem_map.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hk⟩,rfl⟩
    let A := (shiftsIn T).filter (fun a => 0 < w.shift a)
    have sum : ∑ a ∈ A, w.shift a = ∑ a ∈ shiftsIn T, w.shift a :=
      sum_subset (filter_subset _ _) (fun a ha notA => by
        by_contra nz
        exact notA (mem_filter.mpr ⟨ha,Nat.pos_of_ne_zero nz⟩))
    intro he
    rw [← e,sum_map] at he
    change (∑ a ∈ shiftsIn T, -(w.shift a : ℤ)) = -(w.target j : ℤ) at he
    rw [sum_neg_distrib,neg_inj] at he
    apply noShiftOnly j A (fun a ha => (mem_filter.mp ha).2)
    rw [sum]
    exact_mod_cast he.symm
  obtain ⟨partition,minimal,covered,disj,e,pairing⟩ :=
    matchWindowTargetsByHeight w.signed w.active targetLabels mixedLabels shiftLabels bound
      zero ts card height excluded (by
        intro i hi j hj ne
        obtain ⟨a,_,rfl⟩ := mem_image.mp hi
        obtain ⟨b,_,rfl⟩ := mem_image.mp hj
        exact targetSep a b (fun h => ne (congrArg WindowTermLabel.target h))) shiftsOnly
  let toTargets : J ≃ (targetLabels : Finset (WindowTermLabel J M H Y)) :=
    Equiv.ofBijective (fun j => ⟨.target j,tag j⟩) ⟨by
      intro a b eq
      exact it.injective (congrArg Subtype.val eq),by
      rintro ⟨a,ha⟩
      obtain ⟨j,_,rfl⟩ := mem_image.mp ha
      exact ⟨j,rfl⟩⟩
  let toMixed : M ≃ (mixedLabels : Finset (WindowTermLabel J M H Y)) :=
    Equiv.ofBijective (fun m => ⟨.mixed m,mix m⟩) ⟨by
      intro a b eq
      exact im.injective (congrArg Subtype.val eq),by
      rintro ⟨a,ha⟩
      obtain ⟨m,_,rfl⟩ := mem_image.mp ha
      exact ⟨m,rfl⟩⟩
  let copy := toTargets.trans (e.trans toMixed.symm)
  have readCopy (j : J) : ((e (toTargets j)).val : WindowTermLabel J M H Y) =
      WindowTermLabel.mixed (copy j) :=
    (congrArg Subtype.val (toMixed.apply_symm_apply (e (toTargets j)))).symm
  choose T hmember using fun j => pairing (toTargets j)
  let used (j : J) := shiftsIn (T j)
  have ts' (j : J) : WindowTermLabel.target j ∈ T j := (hmember j).2.1
  have ms' (j : J) : WindowTermLabel.mixed (copy j) ∈ T j :=
    readCopy j ▸ (hmember j).2.2.1
  have subT (j : J) : T j ⊆ w.active := fun _ h => covered ▸ mem_biUnion.mpr ⟨T j,(hmember j).1,h⟩
  have onlyTarget (j k : J) (hk : WindowTermLabel.target k ∈ T j) : k = j := by
    by_contra ne
    exact (targetSep j k (fun h => ne h.symm)).not_ge (height (T j) (subT j) (minimal _ (hmember j).1)
      _ (ts' j) _ hk)
  have onlyMixed (j : J) (m : M) (hm : WindowTermLabel.mixed m ∈ T j) : m = copy j := by
    have he := (hmember j).2.2.2 (toMixed m) hm
    exact toMixed.injective (he.trans (toMixed.apply_symm_apply _).symm)
  have noRay (j : J) (y : Y) : WindowTermLabel.ray y ∉ T j := by
    intro h
    have nz : w.ray y ≠ 0 := by simpa only [signed,neg_ne_zero,Nat.cast_ne_zero] using (mem_filter.mp (subT j h)).2
    exact (raySep j y nz).not_ge (by
      simpa only [signed,bandRatioHeight_neg_right] using
        height (T j) (subT j) (minimal _ (hmember j).1) _ (ts' j) _ h)
  have noOffset (j : J) : WindowTermLabel.offset ∉ T j := by
    intro h
    have nz : w.offset ≠ 0 := (mem_filter.mp (subT j h)).2
    exact (offsetSep j nz).not_ge
      (height (T j) (subT j) (minimal _ (hmember j).1) _ (ts' j) _ h)
  have disjoint : (Set.univ : Set J).PairwiseDisjoint used := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro a hi hj
    have neq : T i ≠ T j := fun e => ne (onlyTarget j i (e ▸ ts' i))
    have d := disj (hmember i).1 (hmember j).1 neq
    exact disjoint_left.mp d ((mem_filter.mp hi).2) ((mem_filter.mp hj).2)
  have assembly (j : J) := windowBlockDegree w (T j) j (copy j) (ts' j) (ms' j)
    (onlyTarget j) (onlyMixed j) (noRay j) (noOffset j) (minimal _ (hmember j).1).2.1
  have localEq (j : J) : w.target j = w.mixed (copy j) + ∑ a ∈ used j, w.shift a :=
    (assembly j).1
  have minimalBlock (j : J) : MinimalZeroBlock w.signed (targetBlockLabels (Y := Y) j (copy j) (used j)) :=
    (assembly j).2 ▸ minimal _ (hmember j).1
  have localSum : ∑ j, w.target j = (∑ m, w.mixed m) + ∑ a ∈ univ.biUnion used, w.shift a := by
    simp_rw [localEq,sum_add_distrib,Equiv.sum_comp copy]
    rw [sum_biUnion (fun i _ j _ ne => disjoint (Set.mem_univ i) (Set.mem_univ j) ne)]
  have rem : w.offset =
      ((∑ y, w.ray y) : ℕ) + ((∑ a ∈ (univ : Finset H) \ univ.biUnion used, w.shift a) : ℕ) := by
    have g := w.signed_sum
    rw [zero,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,localSum,
      Nat.cast_add] at g
    have ev := sum_sdiff (f := w.shift) (subset_univ (univ.biUnion used))
    have ev' := congrArg (fun x : ℕ => (x : ℤ)) ev
    simp only [Nat.cast_add] at ev'
    linarith
  exact ⟨⟨copy,used,disjoint,minimalBlock,localEq,rem,fun j a ha => by
    have h := subT j (mem_filter.mp ha).2
    exact Nat.pos_of_ne_zero (by simpa only [signed,neg_ne_zero,Nat.cast_ne_zero] using (mem_filter.mp h).2)⟩⟩

/-- The arithmetic finiteness assumption enters here. One bound for
the entire labelled equality gives the same height bound in every
minimal block. -/
theorem matchFromMinimalSums (S : Alphabet) (N : ℕ)
    (finiteness : ∀ n : ℕ, n ≤ N → PrimitiveBandFiniteness S (Fin n))
    (γ ε : ℝ) (γp : 0 < γ) (εp : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (w : WindowDegrees J M H Y),
      (∀ j, 0 < w.target j) → Fintype.card M ≤ Fintype.card J →
      (∑ i ∈ w.active, w.signed i = 0) →
      w.active.card ≤ N →
      ((∏ i ∈ w.active, outsideBandMass S (w.signed i).natAbs : ℕ) : ℝ) ≤ L^γ →
      (∀ i j, i ≠ j → L^(γ+ε) < (bandRatioHeight (w.target i) (w.target j) : ℝ)) →
      (∀ j y, w.ray y ≠ 0 → L^(γ+ε) < (bandRatioHeight (w.target j) (w.ray y) : ℝ)) →
      (∀ j, w.offset ≠ 0 → L^(γ+ε) < (bandRatioHeight (w.target j) w.offset : ℝ)) →
      (∀ j (U : Finset H), (∀ a ∈ U, 0 < w.shift a) → w.target j ≠ ∑ a ∈ U, w.shift a) →
      Nonempty w.Match := by
  filter_upwards [windowUniformBlockRatios S N finiteness γ ε γp εp] with L heights
  intro w pos degree zero count mass tg ra off noShift
  apply matchOfHeights w pos degree zero (L^(γ+ε)) _ tg ra off noShift
  intro T sub minimal i hi j hj
  have bounded : (∏ x ∈ T, outsideBandMass S (w.signed x).natAbs) ≤
      ∏ x ∈ w.active, outsideBandMass S (w.signed x).natAbs :=
    prod_le_prod_of_subset_of_one_le₀ sub (fun _ _ => Nat.zero_le _) (fun x _ _ =>
      Nat.succ_le_of_lt (outsideBandMass_pos S (w.signed x).natAbs))
  have boundReal : ((∏ x ∈ T, outsideBandMass S (w.signed x).natAbs : ℕ) : ℝ) ≤
      ((∏ x ∈ w.active, outsideBandMass S (w.signed x).natAbs : ℕ) : ℝ) := by
    exact_mod_cast bounded
  exact heights w.signed T ((card_le_card sub).trans count) (fun x hx => (mem_filter.mp (sub hx)).2)
    minimal (boundReal.trans mass) i hi j hj

end WindowDegrees
end ArticleI.Manuscript
