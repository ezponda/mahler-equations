import WindowMassBudget
import WindowGeometricIsolation
import WindowImpulseSlot
import WindowRegularIsolation
import WindowSeedMatching

/-! Synchronize cover, budgets and recovery for one retained summand. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

variable {S : Alphabet} {I M Y : Type} [Fintype I] [Fintype M] [Fintype Y]

/-- Data of an occurrence of an actual integral seed. Distinct
occurrence labels may have identical seed and dilation data. -/
structure WindowOccurrence (S : Alphabet) where
  label : IntegralSeedLabel
  t : ℕ
  s : ℕ
  positive : 0 < t
  dilationPositive : 0 < s
  smooth : s.primeFactors ⊆ S
  conductorSmooth : label.conductor.primeFactors ⊆ S
  coefficient : PowerSeries.coeff t label.series ≠ 0

def WindowOccurrence.degree (o : WindowOccurrence S) : ℕ := o.t*o.s

theorem WindowOccurrence.impulseIndex (o : WindowOccurrence S)
    (impulse : o.label = .impulse) : o.t = 1 := by
  have n := o.coefficient
  rw [impulse,IntegralSeedLabel.impulseCoefficients] at n
  by_contra h
  exact n (if_neg h)

variable {J : ℕ} {a : I → S →₀ ℕ} {L δ m C₁ : ℝ} {K : ℕ}

/-- The shift at a present position is an actual nonzero filter
coefficient. The records include the CRT class before any block
partition is chosen. -/
structure WindowShiftData (a : I → S →₀ ℕ) (J : ℕ) (L δ m : ℝ) (N B : ℕ) where
  degree : WindowBoxTag S J I → ℕ
  filter : WindowBoxTag S J I → Polynomial ℤ
  present : ∀ h, 0 < degree h → h ∈ windowBoxPositions S J a δ m
  support : ∀ h, 0 < degree h → degree h ∈ (filter h).support
  bounded : ∀ h, degree h ≤ B
  residues : ∀ (p : S) h, h ∈ windowBoxPositions S J a δ m →
    ∀ d ∈ (filter h).support, d ≠ 0 →
      let H := windowBoxSize S a L δ m h
      d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(N+1)]

def WindowShiftData.shift {N B : ℕ} (f : WindowShiftData a J L δ m N B)
    (h : WindowBoxTag S J I) : ℕ := f.degree h*windowBoxSize S a L δ m h

/-- The arithmetic output of isolation, with actual used shift labels.
In particular, the remaining Taylor degree belongs only to the rays. -/
def WindowDegrees.Isolated
    (w : WindowDegrees I M (WindowBoxTag S J I) Y)
    (u : I → ℕ) (copies : M → WindowOccurrence S) (regular : Finset I) : Prop :=
  ∃ pair : w.Match,
    (∀ i ∈ regular, (copies (pair.copy i)).label ≠ .impulse ∧
      ∃ T : Finset S, T.map (windowNearEmbedding S J i) = pair.used i ∧
        (∀ p ∈ T, 0 < a i p ∧ p.val ∣ (copies (pair.copy i)).label.conductor) ∧
        let b := ∏ p ∈ T, p.val
        (copies (pair.copy i)).s = index S (a i)/b ∧
          (copies (pair.copy i)).t = b*u i-(b*∑ h ∈ pair.used i, w.shift h)/index S (a i)) ∧
    (∀ i ∉ regular, (copies (pair.copy i)).label = .impulse ∧
      pair.used i = ∅ ∧ (copies (pair.copy i)).s = index S (a i)) ∧
    0 ≤ w.offset ∧ (∀ h, (∀ i, h ∉ pair.used i) → w.shift h = 0) ∧
      w.offset = ((∑ y, w.ray y) : ℕ)

/-- Starting at a labelled minimal-block matching, the two sieves
and the actual seed coefficients yield exactly the regular and
impulse alternatives of the manuscript's isolation lemma. -/
theorem finishWindowIsolation {N B small width : ℕ}
    (hs : PrimeSet S) (cover : TaggedCoverAt S J a L δ m C₁ K)
    (f : WindowShiftData a J L δ m N B)
    (u : I → ℕ) (regular : Finset I) (copies : M → WindowOccurrence S) (ry : Y → ℕ)
    (h : ℤ)
    (w : WindowDegrees I M (WindowBoxTag S J I) Y :=
      ⟨fun i => u i*index S (a i),fun j => (copies j).degree,f.shift,ry,h⟩)
    (shape : w = ⟨fun i => u i*index S (a i),fun j => (copies j).degree,f.shift,ry,h⟩)
    (pair : w.Match)
    (cap : h ≤ (width : ℤ)) (widthBox : ∀ j ∈ windowBoxPositions S J a δ m,
      width < windowBoxSize S a L δ m j)
    (budget : Fintype.card (WindowBoxTag S J I) ≤ N)
    (allow : ∀ (j : M) (p : S), (copies j).label.conductor.factorization p.val+N ≤ K)
    (annulus : ∀ i, L ≤ (index S (a i) : ℝ))
    (mulPos : ∀ i, 0 < u i) (mulOne : ∀ i ∉ regular, u i = 1)
    (coprime : ∀ i ∈ regular, ∀ p : S, ¬ p.val ∣ u i)
    (top : (univ.filter fun j => (copies j).label ≠ .impulse).card ≤ regular.card)
    (smallCopies : ∀ j, (copies j).label = .impulse ∨
       (∃ h ∈ windowBoxPositions S J a δ m,
        (copies j).label.conductor*(copies j).s ∣ windowBoxSize S a L δ m h) →
      (copies j).t ≤ small)
    (sieveSmall : ∀ i ∈ regular, ∀ (j : M) (A : Finset (WindowBoxTag S J I)),
      (∀ k ∈ A, 0 < f.shift k) → (copies j).t ≤ small →
      u i*index S (a i) ≠ (∑ k ∈ A, f.shift k)+(copies j).degree)
    (sieveCong : ∀ i ∈ regular, ∀ (j : M) (A : Finset (WindowBoxTag S J I)),
      (∀ k ∈ A, 0 < f.shift k) →
      ⌊L^δ⌋₊ < (copies j).label.conductor*((copies j).s/(copies j).s.gcd (index S (a i))) →
      ¬ u i*index S (a i) ≡ (∑ k ∈ A, f.shift k) [MOD (copies j).s])
    (unshifted : ∀ (i : I),
      w.target i = index S (a i) → L ≤ (w.target i : ℝ) →
      (w.target i).primeFactors ⊆ S →
      0 < w.mixed (pair.copy i) → (w.mixed (pair.copy i)).primeFactors ⊆ S →
      (pair.used i).card ≤ N →
      (∀ k ∈ pair.used i, k ∈ windowBoxPositions S J a δ m ∧ 0 < f.degree k ∧ f.degree k ≤ B ∧
        w.shift k = f.degree k*windowBoxSize S a L δ m k) →
      pair.used i = ∅ ∧ w.mixed (pair.copy i) = w.target i) :
    w.Isolated (a := a) u copies regular := by
  subst w
  let w : WindowDegrees I M (WindowBoxTag S J I) Y :=
    ⟨fun i => u i*index S (a i),fun j => (copies j).degree,f.shift,ry,h⟩
  let interior (j : M) := ∃ k ∈ windowBoxPositions S J a δ m,
    (copies j).label.conductor*(copies j).s ∣ windowBoxSize S a L δ m k
  have classify := WindowDegrees.Match.seedClassification (w := w) pair regular
    (fun j => (copies j).label) (fun j => (copies j).t) (fun j => (copies j).s)
    (fun _ => rfl) (fun j => (copies j).positive) interior small smallCopies
    (fun i hi j A act _ => sieveSmall i hi j A act) top
  have degreePos (k : WindowBoxTag S J I) (pos : 0 < f.shift k) : 0 < f.degree k := by
    apply Nat.pos_of_ne_zero
    intro z
    exact pos.ne' (by simp [WindowShiftData.shift,z])
  have act (i : I) (k : WindowBoxTag S J I) (hk : k ∈ pair.used i) :
      0 < f.degree k := degreePos k (pair.activeShift i k hk)
  have inside (i : I) (k : WindowBoxTag S J I) (hk : k ∈ pair.used i) :
      k ∈ windowBoxPositions S J a δ m := f.present k (act i k hk)
  have length (i : I) : (pair.used i).card ≤ N := (card_le_univ _).trans budget
  have residual := WindowDegrees.Match.windowResidual (w := w) pair width cap
    (fun j pos => (widthBox j (f.present j (degreePos j pos))).trans_le
      (Nat.le_mul_of_pos_left _ (degreePos j pos)))
  refine ⟨pair,?_,?_,residual⟩
  · intro i hi
    let j := pair.copy i
    let o := copies j
    obtain ⟨reg,ext⟩ := classify.1 i hi
    refine ⟨reg,?_⟩
    have equality : u i*index S (a i) = (∑ k ∈ pair.used i, f.shift k)+o.t*o.s := by
      have bal := pair.block i
      exact bal.trans (add_comm _ _)
    exact cover.regularSlot hs i N (u i) o.s o.t (mulPos i) o.dilationPositive o.positive
      o.label o.coefficient o.smooth o.conductorSmooth (fun k hk div => ext ⟨k,hk,div⟩)
      (allow j) (coprime i hi) (pair.used i) (length i) (fun k hk => inside i k hk)
      f.degree f.filter (fun k hk => ⟨f.support k (act i k hk),(act i k hk).ne'⟩)
      (fun p k hk => f.residues p k (inside i k hk))
      (sieveCong i hi j (pair.used i) (pair.activeShift i)) equality
  · intro i hi
    have imp := classify.2 i hi
    have idx := (copies (pair.copy i)).impulseIndex imp
    have mdeg : w.mixed (pair.copy i) = (copies (pair.copy i)).s := by
      change (copies (pair.copy i)).t * (copies (pair.copy i)).s = _
      rw [idx,one_mul]
    have tdeg : w.target i = index S (a i) := by
      change u i*index S (a i) = _
      rw [mulOne i hi,one_mul]
    obtain ⟨noShift,degree⟩ := unshifted i tdeg (by rw [tdeg]; exact annulus i)
      (by rw [tdeg]; exact smoothIndexPrimeFactors S hs _) (by rw [mdeg]; exact (copies _).dilationPositive)
      (by rw [mdeg]; exact (copies _).smooth) (length i)
      (fun k hk => ⟨inside i k hk,act i k hk,f.bounded k,rfl⟩)
    exact ⟨imp,noShift,mdeg.symm.trans (degree.trans tdeg)⟩


end ArticleI.Manuscript
