import Exact.Elimination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open ArticleI Finset Matrix MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section

private def appendLast {X : Type} {t : ℕ} (f : Fin t → X) (x : X) : Fin (t+1) → X :=
  Fin.lastCases x f

private theorem appendLast_injective {X : Type} {t : ℕ} {f : Fin t → X} {x : X}
    (hf : Function.Injective f) (hx : x ∉ Set.range f) : Function.Injective (appendLast f x) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i
  · refine Fin.lastCases (fun _ => rfl) (fun j => ?_) j
    simp only [appendLast,Fin.lastCases_last,Fin.lastCases_castSucc]
    exact fun e => (hx ⟨j,e.symm⟩).elim
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [appendLast,Fin.lastCases_last,Fin.lastCases_castSucc]
      exact fun e => (hx ⟨i,e⟩).elim
    · simp only [appendLast,Fin.lastCases_castSucc]
      exact fun e => congrArg Fin.castSucc (hf e)

private theorem largestNonzeroMinor {J I R : Type} [Fintype J] [Fintype I] [CommRing R]
    [Nontrivial R] (A : Matrix J I R) :
    ∃ (t : ℕ) (rows : Fin t ↪ J) (cols : Fin t ↪ I), (A.submatrix rows cols).det ≠ 0 ∧
      ∀ (u : ℕ) (r : Fin u ↪ J) (c : Fin u ↪ I), (A.submatrix r c).det ≠ 0 → u ≤ t := by
  let ranks : Finset ℕ := (range (Fintype.card J+1)).filter fun t =>
    ∃ (r : Fin t ↪ J) (c : Fin t ↪ I), (A.submatrix r c).det ≠ 0
  have zero : 0 ∈ ranks := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
    exact ⟨⟨Fin.elim0,fun j => j.elim0⟩,⟨Fin.elim0,fun i => i.elim0⟩,by simp⟩
  let t := ranks.max' ⟨0,zero⟩
  obtain ⟨r,c,nz⟩ := (mem_filter.mp (ranks.max'_mem ⟨0,zero⟩)).2
  refine ⟨t,r,c,nz,fun u rr cc n => ?_⟩
  have le : u ≤ Fintype.card J := by simpa using Fintype.card_le_of_injective rr rr.injective
  exact ranks.le_max' u (mem_filter.mpr ⟨mem_range.mpr (by omega),rr,cc,n⟩)

/-- The signed maximal minors used in the printed descent. -/
def descentCofactor {J I R : Type} [CommRing R] {t : ℕ} (A : Matrix J I R)
    (rows : Fin t → J) (cols : Fin (t+1) → I) (j : Fin (t+1)) : R :=
  (-1)^((Fin.last t).val+j.val)*(A.submatrix rows (cols ∘ j.succAbove)).det

/-- A common set of rows for the signed column dependence, including the empty minor. -/
theorem signedMinorDependence {J I R : Type} [Fintype J] [Fintype I] [CommRing R]
    [IsDomain R] (A : Matrix J I R) (more : Fintype.card J < Fintype.card I) :
    ∃ (t : ℕ) (rows : Fin t ↪ J) (cols : Fin (t+1) ↪ I),
      descentCofactor A rows cols (Fin.last t) ≠ 0 ∧
      ∀ r : J, ∑ j : Fin (t+1), descentCofactor A rows cols j * A r (cols j) = 0 := by
  obtain ⟨t,r,c,nz,maximal⟩ := largestNonzeroMinor A
  have jt : t ≤ Fintype.card J := by simpa using Fintype.card_le_of_injective r r.injective
  have notSurj : ¬Function.Surjective c := by
    intro surj
    have le : Fintype.card I ≤ t := by simpa using Fintype.card_le_of_surjective c surj
    omega
  obtain ⟨extra,hExtra⟩ := not_forall.mp notSurj
  let cols : Fin (t+1) ↪ I := ⟨appendLast c extra, appendLast_injective c.injective hExtra⟩
  refine ⟨t,r,cols,?_,?_⟩
  · have eq : (cols : Fin (t+1) → I) ∘ (Fin.last t).succAbove = c := by
      funext i
      simp [cols,appendLast]
    rw [descentCofactor,eq]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) nz
  · intro j
    let B : Matrix (Fin (t+1)) (Fin (t+1)) R := A.submatrix (appendLast r j) cols
    have detZero : B.det = 0 := by
      by_cases existsRow : j ∈ Set.range r
      · obtain ⟨i,e⟩ := existsRow
        apply Matrix.det_zero_of_row_eq (i:=Fin.last t) (j:=i.castSucc) (Fin.castSucc_ne_last i).symm
        funext q
        simp [B,appendLast,e]
      · by_contra n
        have le := maximal (t+1) ⟨appendLast r j,appendLast_injective r.injective existsRow⟩ cols n
        omega
    rw [Matrix.det_succ_row B (Fin.last t)] at detZero
    convert detZero using 1
    apply sum_congr rfl
    intro u _
    have subEq :
        B.submatrix (Fin.last t).succAbove u.succAbove = A.submatrix r (cols ∘ u.succAbove) := by
      ext i v
      simp [B,appendLast,Matrix.submatrix_apply]
    rw [subEq, show B (Fin.last t) u = A j (cols u) by simp [B,appendLast],descentCofactor]
    ring

private theorem determinantDegrees {ι Y : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (Form Y))
    {h d : ℕ} (bound : ∀ i j, Degrees h d (A i j)) :
    Degrees (Fintype.card ι*h) (Fintype.card ι*d) A.det := by
  rw [Matrix.det_apply']
  apply degreesSum
  intro σ _
  let c : ℤ := Equiv.Perm.sign σ
  change Degrees _ _ ((c : Form Y) * ∏ i, A (σ i) i)
  rw [← map_intCast (C : K →+* Form Y)]
  simpa only [zero_add,card_univ] using
    degreesMul (degreesConst (h:=0) (d:=0) (c : K))
      (degreeProd univ (fun i => A (σ i) i) (fun i => bound (σ i) i))

set_option maxHeartbeats 1200000 in
theorem descentCofactorDegrees {J I Y : Type} {t : ℕ} (A : Matrix J I (Form Y))
    (rows : Fin t → J) (cols : Fin (t+1) → I) (j : Fin (t+1))
    {h d : ℕ} (bound : ∀ i j, Degrees h d (A i j)) :
    Degrees (t*h) (t*d) (descentCofactor A rows cols j) := by
  let M : Matrix (Fin t) (Fin t) (Form Y) := A.submatrix rows (cols ∘ j.succAbove)
  have bd := determinantDegrees (Y:=Y) (h:=h) (d:=d) M
    (fun i l => bound (rows i) (cols (j.succAbove l)))
  rw [Fintype.card_fin] at bd
  let c : K := (-1)^((Fin.last t).val+j.val)
  have hsign : (-1 : Form Y)^((Fin.last t).val+j.val) = C c := by simp [c]
  change Degrees (t*h) (t*d) ((-1)^((Fin.last t).val+j.val)*M.det)
  rw [hsign]
  exact degreesRaise (degreesMul (degreesConst (ι:=Y) (h:=0) (d:=0) c) bd) (by simp) (by simp)

end
end I4Contacto
