import WindowCopyPartition
import WindowIndexEquiv

/-! Slot options for the signed count. All three labels of a local
choice are retained: the operator tag, the seed index, and the
filter exponent at each position. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {X Y I π : Type} {g : X ⊕ Y → Series}
variable {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}

abbrev CopyTag (i : copies m) := (e i.val.1).terms N

def copyDilation (i : copies m) (a : CopyTag (e := e) (N := N) i) : ℕ :=
  (e i.val.1).smooth a.val * (e i.val.1).initial a.val

def copySeed (i : copies m) (a : CopyTag (e := e) (N := N) i) : IntegralSeedLabel :=
  (e i.val.1).seed a.val

def copyScalar (i : copies m) (a : CopyTag (e := e) (N := N) i) : K :=
  (e i.val.1).scalar a.val

theorem copyDilation_pos (i : copies m) (a : CopyTag (e := e) (N := N) i) :
    0 < copyDilation i a :=
  Nat.mul_pos ((e i.val.1).smoothPositive a.val) ((e i.val.1).initialPositive a.val)

structure SlotSpec (I π : Type) (positions : Finset π) where
  target : I → ℕ
  regular : I → Prop
  near : I → positions → Prop

variable {positions small : Finset π} {H : π → ℕ} {P : π → Polynomial ℤ}
variable (s : SlotSpec I π positions)

abbrev LocalData (j : I) (i : MixedCopy m) :=
  CopyTag (e := e) (N := N) (mixedLabel m i) × (Fin (s.target j + 1) ×
    (∀ a : positions, Fin ((P a.val).natDegree + 1)))

structure IsLocal (j : I) (i : MixedCopy m) (a : LocalData (e := e) (N := N) (P := P) s j i) :
    Prop where
  scalar : copyScalar (mixedLabel m i) a.1 ≠ 0
  seed : PowerSeries.coeff a.2.1.val (copySeed (mixedLabel m i) a.1).series ≠ 0
  filter : ∀ k, (P k.val).coeff (a.2.2 k).val ≠ 0
  off : ∀ k, ¬s.near j k → (a.2.2 k).val = 0
  degree : a.2.1.val * copyDilation (mixedLabel m i) a.1 +
    (∑ k : positions, (a.2.2 k).val * H k.val) = s.target j
  typeOf : s.regular j ↔ copySeed (mixedLabel m i) a.1 ≠ .impulse
  exterior : s.regular j → ∀ k ∈ positions, ¬
    (copySeed (mixedLabel m i) a.1).conductor * copyDilation (mixedLabel m i) a.1 ∣ H k

abbrev SlotWord (j : I) (i : MixedCopy m) :=
  {a : LocalData (e := e) (N := N) (P := P) s j i // IsLocal (H := H) s j i a}

def SlotWord.weight {j : I} {i : MixedCopy m} (a : SlotWord (e := e) (N := N) (P := P) (H := H) s j i) : K :=
  copyScalar (mixedLabel m i) a.val.1 *
    PowerSeries.coeff a.val.2.1.val (copySeed (mixedLabel m i) a.val.1).series *
      ∏ k : positions, ((P k.val).coeff (a.val.2.2 k).val : K) / ((P k.val).coeff 0 : K)

abbrev RayData (h : ℕ) :=
  ∀ i : RayCopy m, CopyTag (e := e) (N := N) (rayLabel m i) × Fin (h+1)

structure IsRayWord (h : ℕ) (a : RayData (e := e) (m := m) (N := N) h) : Prop where
  scalar : ∀ j, copyScalar (rayLabel m j) (a j).1 ≠ 0
  seed : ∀ j, PowerSeries.coeff (a j).2.val (copySeed (rayLabel m j) (a j).1).series ≠ 0
  degree : ∑ j : RayCopy m, (a j).2.val * copyDilation (rayLabel m j) (a j).1 = h

abbrev RayWord (h : ℕ) := {a : RayData (e := e) (m := m) (N := N) h // IsRayWord h a}

def RayWord.weight {h : ℕ} (a : RayWord (e := e) (m := m) (N := N) h) : K :=
  ∏ j : RayCopy m, copyScalar (rayLabel m j) (a.val j).1 *
    PowerSeries.coeff (a.val j).2.val (copySeed (rayLabel m j) (a.val j).1).series

variable [Fintype I]

def rowEntry (j : I) (i : MixedCopy m) : K :=
  ∑ a : SlotWord (e := e) (N := N) (H := H) (P := P) s j i, SlotWord.weight s a

def polarizedMonomial : K :=
  ∑ σ : I ≃ MixedCopy m, ∏ j, rowEntry (e := e) (N := N) (H := H) (P := P) s j (σ j)

/-- An equivalence here is genuinely between slots and the copies
of this monomial. No padding or silent truncation is used when the
monomial has a smaller mixed degree. -/
abbrev RestoredWord (h : ℕ) :=
  (Σ σ : I ≃ MixedCopy m,
    ∀ j, SlotWord (e := e) (N := N) (H := H) (P := P) s j (σ j)) ×
      RayWord (e := e) (m := m) (N := N) h

def RestoredWord.weight {h : ℕ}
    (a : RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h) : K :=
  (∏ j, SlotWord.weight s (a.1.2 j)) * a.2.weight

theorem sum_restoredWeight (h : ℕ) :
    (∑ a : RestoredWord (e := e) (m := m) (N := N) (H := H) (P := P) s h, a.weight s) =
      polarizedMonomial (e := e) (m := m) (N := N) (H := H) (P := P) s *
      ∑ a : RayWord (e := e) (m := m) (N := N) h, a.weight := by
  rw [Fintype.sum_prod_type,polarizedMonomial,sum_mul,Fintype.sum_sigma]
  apply sum_congr rfl
  intro σ _
  simp only [RestoredWord.weight,← mul_sum,← sum_mul]
  congr 1
  exact (Fintype.prod_sum _).symm

end ArticleI.Manuscript.WindowRawArrays
