import WindowNearEncoding

/-! Restore an admissible regular choice from its fixed near-shift
label. Only choices with nonzero scalar and Taylor weight are restored. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ} {P : WindowBoxTag S G I → Polynomial ℤ}

abbrev NearChoices (S : Alphabet) (B : ℕ) := S → Fin (B+1)

def NearChoices.active {B : ℕ} (d : NearChoices S B) : Finset S :=
  univ.filter (fun p => (d p).val ≠ 0)

def NearChoices.multiplier {B : ℕ} (d : NearChoices S B) : ℕ :=
  ∏ p ∈ d.active, p.val

def NearChoices.total {B : ℕ} (d : NearChoices S B) (a : S →₀ ℕ) (L δ : ℝ) : ℕ :=
  ∑ p ∈ d.active, (d p).val*nearWindowBox S a p (windowPadding S L δ)

def NearChoices.correction {B : ℕ} (d : NearChoices S B) (a : S →₀ ℕ) (L δ : ℝ) : ℕ :=
  d.multiplier*d.total a L δ/index S a

def NearChoices.weights {B : ℕ} (d : NearChoices S B) (P : WindowBoxTag S G I → Polynomial ℤ) (j : I) : K :=
  ∏ p ∈ d.active, ((P (windowNearEmbedding S G j p)).coeff (d p).val:K) /
    ((P (windowNearEmbedding S G j p)).coeff 0:K)

def NearChoices.good {B : ℕ} (d : NearChoices S B) (P : WindowBoxTag S G I → Polynomial ℤ)
    (a : I → S →₀ ℕ) (j : I) (f : ℕ) : Prop :=
  ∀ p ∈ d.active, 0 < a j p ∧ p.val ∣ f ∧ (P (windowNearEmbedding S G j p)).coeff (d p).val ≠ 0

abbrev GoodNearChoices (a : I → S →₀ ℕ) (j : I) (P : WindowBoxTag S G I → Polynomial ℤ)
    (F B : ℕ) :=
  {d : NearChoices S B // d.good P a j F}

/-- Recover both local indices with their original sign and the
exact filter exponents, using one fixed candidate label. -/
theorem restoreRegularWord (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (u : I → ℕ) (regular : Finset I) (j : I) (hj : j ∈ regular) (i : MixedCopy m) (B : ℕ)
    (d : NearChoices S B) (tag : CopyTag (e := e) (N := N) (mixedLabel m i))
    (ne : copySeed (mixedLabel m i) tag ≠ .impulse)
    (ok : d.good P a j (copySeed (mixedLabel m i) tag).conductor)
    (fit : d.total (a j) L δ < u j*index S (a j))
    (dilation : copyDilation (mixedLabel m i) tag = index S (a j)/d.multiplier)
    (scalar : copyScalar (mixedLabel m i) tag ≠ 0)
    (seed : PowerSeries.coeff (d.multiplier*u j-d.correction (a j) L δ) (copySeed (mixedLabel m i) tag).series ≠ 0)
    (constant : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).coeff 0 ≠ 0) :
    let s := taggedSlotSpec (G := G) a δ mesh u regular
    ∃ word : SlotWord (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P) s j i,
      word.val.1 = tag ∧ word.val.2.1.val = d.multiplier*u j-d.correction (a j) L δ ∧
      (∀ q : windowBoxPositions S G a δ mesh,
        (word.val.2.2 q).val = nearDegree j (fun p => (d p).val) q.val) ∧
      word.weight s =
        copyScalar (mixedLabel m i) tag *
          PowerSeries.coeff (d.multiplier*u j-d.correction (a j) L δ) (copySeed (mixedLabel m i) tag).series *
          d.weights P j := by
  intro s
  let positions := windowBoxPositions S G a δ mesh
  let f := (copySeed (mixedLabel m i) tag).conductor
  let t := d.multiplier*u j-d.correction (a j) L δ
  let A := d.total (a j) L δ
  let w := nearDegree (G := G) j (fun p => (d p).val)
  have read := inverseWindowSlot S hs (a j) (windowPadding S L δ) (fun p => (d p).val)
    d.active f (u j) (copySeed (mixedLabel m i) tag).conductor_pos
    (fun p hp => ⟨(ok p hp).1,(ok p hp).2.1⟩) fit
  have bal : A+t*copyDilation (mixedLabel m i) tag = u j*index S (a j) :=
    dilation ▸ read.2.2.2.2.2.symm
  have sp := copyDilation_pos (mixedLabel m i) tag
  have tBound : t < s.target j + 1 := Nat.lt_succ_of_le <|
    (Nat.le_mul_of_pos_right _ sp).trans <| (Nat.le_add_left _ _).trans_eq bal
  have coeff (q : positions) : (P q.val).coeff (w q.val) ≠ 0 := by
    by_cases hz : w q.val = 0
    · simpa only [hz] using constant q.val q.property
    · obtain ⟨p,hp⟩ : ∃ p, q.val = windowNearEmbedding S G j p := by
        by_contra absent
        exact hz (nearDegree_eq_zero_of_not_owned j _ q.val absent)
      have hd : (d p).val ≠ 0 := by
        rw [hp,show w (windowNearEmbedding S G j p) = (d p).val from nearDegree_on j _ p] at hz
        exact hz
      have active : p ∈ d.active := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [hp,show w (windowNearEmbedding S G j p) = (d p).val from nearDegree_on j _ p]
      exact (ok p active).2.2
  have present (p : S) (hp : (d p).val ≠ 0) : 0 < a j p := (ok p (mem_filter.mpr ⟨mem_univ _,hp⟩)).1
  have factor : index S (a j) ∣ f * copyDilation (mixedLabel m i) tag := by
    rw [dilation]
    exact read.2.2.2.2.1
  let word : SlotWord (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P) s j i :=
    ⟨⟨tag,⟨t,tBound⟩,fun q => ⟨w q.val,Nat.lt_succ_of_le
        (Polynomial.le_natDegree_of_ne_zero (coeff q))⟩⟩,
      ⟨scalar,seed,coeff,fun q hq => nearDegree_eq_zero_of_not_owned j _ q.val hq,
        by
          change t*copyDilation (mixedLabel m i) tag +
              (∑ q : positions, w q.val*windowBoxSize S a L δ mesh q.val) = u j*index S (a j)
          rw [nearDegree_sum j _ present,add_comm]
          exact bal,
        ⟨fun _ => ne,fun _ => hj⟩,
        fun _ q hq div => cover.targetNotDivides q hq j (factor.trans div)⟩⟩
  refine ⟨word,rfl,rfl,fun _ => rfl,?_⟩
  change _ * _ * (∏ q : positions, ((P q.val).coeff (w q.val):K)/((P q.val).coeff 0:K)) = _
  rw [nearDegree_prod j _ present constant]
  rfl

end ArticleI.Manuscript.WindowRawArrays
