import Core.Statements
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic

noncomputable section
namespace II105
open MvPolynomial Finset
open scoped Classical

variable {K L C : Type*} [Field K] [Field L] [Algebra K L]

/-- A row of the specialized recurrence. Its support is finite and repeated
indices have been collected once. -/
abbrev AffineRow (K C : Type*) [Zero K] := K × (C →₀ K)

def rowValue (r : AffineRow K C) (v : C → L) : L :=
  algebraMap K L r.1 + r.2.sum (fun i a => algebraMap K L a * v i)

def coordinate (i : C) : AffineRow K C := (0, Finsupp.single i 1)

@[simp] theorem coordinateValue (i : C) (v : C → L) :
    rowValue (coordinate (K := K) i) v = v i := by
  simp [rowValue,coordinate,Finsupp.sum_single_index]

theorem sum_add_row (r s : AffineRow K C) (v : C → L) :
    rowValue (r+s) v = rowValue r v + rowValue s v := by
  unfold rowValue
  simp only [Prod.fst_add, Prod.snd_add, map_add]
  rw [Finsupp.sum_add_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  ac_rfl

theorem scalar_row (a : K) (r : AffineRow K C) (v : C → L) :
    rowValue (a • r) v = algebraMap K L a * rowValue r v := by
  change algebraMap K L (a*r.1) + (a • r.2).sum (fun i a => algebraMap K L a * v i) = _
  unfold rowValue
  simp only [map_mul,mul_add]
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.sum, Finsupp.sum, mul_sum]
  simp [mul_assoc]

theorem sum_rows {ι : Type*} (s : Finset ι) (r : ι → AffineRow K C) (v : C → L) :
    rowValue (∑ i ∈ s, r i) v = ∑ i ∈ s, rowValue (r i) v := by
  induction s using Finset.induction_on with
  | empty => simp [rowValue]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,sum_add_row,ih]

def substitute (r : AffineRow K C) (s : C → AffineRow K C) : AffineRow K C :=
  (r.1, 0) + ∑ i ∈ r.2.support, r.2 i • s i

theorem substituteValue (r : AffineRow K C) (s : C → AffineRow K C) (v : C → L) :
    rowValue (substitute r s) v = rowValue r (fun i => rowValue (s i) v) := by
  rw [substitute,sum_add_row,sum_rows]
  simp only [scalar_row]
  simp [rowValue,Finsupp.sum]

def advance (s : ℕ → C → AffineRow K C) (h : ℕ) (i : C) : ℕ → AffineRow K C
  | 0 => coordinate i
  | k+1 => substitute (advance s h i k) (s (h+k))

theorem advanceValue (s : ℕ → C → AffineRow K C) (value : ℕ → C → L)
    (step : ∀ h i, value h i = rowValue (s h i) (value (h+1)))
    (h : ℕ) (i : C) (k : ℕ) : rowValue (advance s h i k) (value (h+k)) = value h i := by
  induction k with
  | zero => simp [advance]
  | succ k ih =>
    rw [advance, show h+(k+1)=h+k+1 by omega, substituteValue]
    simpa only [← step] using ih

theorem closeTerminal {I : Type*} [Fintype I] (value : ℕ → C → L)
    (s : ℕ → C → AffineRow K C)
    (step : ∀ h i, value h i = rowValue (s h i) (value (h+1)))
    (pivot : ℕ → Prop) (indep : ∀ h, pivot h → AlgebraicIndependent K (value h))
    (depth : ∀ h : ℕ, ∃ H ≥ h, pivot H)
    (levels : I → ℕ) (coord : I → C) :
    TerminalConclusion (K := K) pivot value (fun i => value (levels i) (coord i)) levels := by
  let bound := univ.sup levels
  obtain ⟨H,hH,hp⟩ := depth bound
  refine ⟨⟨H,fun i => (le_sup (mem_univ i) : levels i ≤ bound).trans hH,hp⟩,?_⟩
  intro H hie good
  let rows := fun i : I => advance s (levels i) (coord i) (H-levels i)
  let cols := univ.biUnion (fun i : I => (rows i).2.support)
  let en : Fin cols.card ≃ ↥cols := (Fintype.equivFinOfCardEq (Fintype.card_coe cols)).symm
  let em : Fin cols.card ↪ C := en.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨⟨cols.card,em,fun i => (rows i).1,fun i j => (rows i).2 (em j),?_⟩,?_⟩
  · intro i
    have hh := advanceValue s value step (levels i) (coord i) (H-levels i)
    rw [Nat.add_sub_of_le (hie i)] at hh
    change value (levels i) (coord i) = _
    rw [← hh]
    change rowValue (rows i) (value H) = _ + ∑ j, _
    unfold rowValue Finsupp.sum
    congr 1
    let f (j : C) := algebraMap K L ((rows i).2 j) * value H j
    change (∑ j ∈ (rows i).2.support, f j) = ∑ j, f ((en j).val)
    calc
      _ = ∑ j ∈ cols, f j := by
        apply Finset.sum_subset (subset_biUnion_of_mem (fun j => (rows j).2.support) (mem_univ i))
        intro j _ hj
        dsimp [f]
        rw [Finsupp.notMem_support_iff.mp hj,map_zero,zero_mul]
      _ = ∑ j : ↥cols, f j.val := (Finset.sum_coe_sort cols f).symm
      _ = _ := (en.sum_comp (fun j => f j.val)).symm
  · intro m e b M f
    exact AffineElimination.affine_elimination (K:=K) (E:=K) M b _
      ((indep H good).comp e e.injective) f

end II105
