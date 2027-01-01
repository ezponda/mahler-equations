import WindowSlotWords
import WindowSeedSupport

/-! The ray choices are the actual labelled Taylor coefficient of
the ray monomial, cut off on the same prefix as the window. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

section
variable {ι : Type} [Fintype ι]

theorem coefficientByBoundedDegrees (f : ι → Series) (h : ℕ) :
    PowerSeries.coeff h (∏ i, f i) =
      ∑ a : ι → Fin (h+1), if (∑ i, (a i).val) = h
        then ∏ i, PowerSeries.coeff (a i).val (f i) else 0 := by
  rw [PowerSeries.coeff_prod]
  let Q := {a : ι → Fin (h+1) // (∑ i, (a i).val) = h}
  let relabel : (univ : Finset ι).finsuppAntidiag h ≃ Q :=
    { toFun := fun a =>
        ⟨fun i => ⟨a.val i,Nat.lt_succ_of_le ((single_le_sum
          (s := (univ : Finset ι)) (f := a.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq
            (mem_finsuppAntidiag.mp a.property).1)⟩,(mem_finsuppAntidiag.mp a.property).1⟩
      invFun := fun a =>
        ⟨Finsupp.equivFunOnFinite.symm (fun i => (a.val i).val),
          mem_finsuppAntidiag.mpr ⟨by simpa using a.property,subset_univ _⟩⟩
      left_inv := fun a => Subtype.ext (by ext i; simp)
      right_inv := fun a => Subtype.ext (by funext i; apply Fin.ext; simp) }
  have lhs : (∑ l ∈ (univ : Finset ι).finsuppAntidiag h,
        ∏ i, PowerSeries.coeff (l i) (f i)) =
      ∑ a : Q, ∏ i, PowerSeries.coeff (a.val i).val (f i) :=
    (Finset.sum_attach _ _).symm.trans (Fintype.sum_equiv relabel _ _ fun _ => rfl)
  rw [lhs,← sum_filter]
  symm
  exact Finset.sum_subtype (p := fun x : ι → Fin (h+1) => (∑ i, (x i).val) = h)
    _ (fun x => by simp) (fun x => ∏ i, PowerSeries.coeff (x i).val (f i))

end

variable {X Y : Type} {g : X ⊕ Y → Series}
variable (e : ∀ j, WindowFactorExpansion (g j))
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}

theorem rayFactorCoefficient (i : RayCopy m) (n h : ℕ) (nh : n ≤ h) (hN : h ≤ N)
    (shape : ∀ j d t, t ∈ (e j).terms d ↔ (e j).smooth t ≤ d) :
    PowerSeries.coeff n (g (.inr i.1)) =
      ∑ a : CopyTag (e := e) (N := N) (rayLabel m i) × Fin (h+1),
        if a.2.val * copyDilation (rayLabel m i) a.1 = n then
          copyScalar (rayLabel m i) a.1 * PowerSeries.coeff a.2.val
            (copySeed (rayLabel m i) a.1).series else 0 := by
  let j := rayLabel m i
  change PowerSeries.coeff n (g j.val.1) = _
  rw [weightAtCutoff (e j.val.1) (shape _) (nh.trans hN),Fintype.sum_prod_type]
  rw [Finset.sum_subtype (p := fun a => a ∈ (e j.val.1).terms N) _ (fun _ => Iff.rfl)]
  apply sum_congr rfl
  intro a _
  let s := copyDilation (rayLabel m i) a
  have sp := copyDilation_pos (rayLabel m i) a
  by_cases div : s ∣ n
  · obtain ⟨t,ht⟩ := div
    have le : t ≤ h := (Nat.le_mul_of_pos_right _ sp).trans
      ((show t*s ≤ n by rw [ht,mul_comm]).trans nh)
    let j : Fin (h+1) := ⟨t,Nat.lt_succ_of_le le⟩
    have eq : j.val*s = n := by simp [j,ht,mul_comm]
    rw [sum_eq_single_of_mem j (mem_univ j)]
    · rw [if_pos eq]
      unfold WindowFactorExpansion.weight
      change copyScalar (rayLabel m i) a * PowerSeries.coeff n
        (V s (copySeed (rayLabel m i) a).series) = _
      rw [← eq, coeffDilatedSeedMul _ sp]
    · intro k _ ne
      refine if_neg fun ht' => ne (Fin.ext ?_)
      exact Nat.eq_of_mul_eq_mul_right sp (ht'.trans eq.symm)
  · change _ = ∑ t : Fin (h+1), if t.val*s = n then
      copyScalar (rayLabel m i) a * PowerSeries.coeff t.val (copySeed (rayLabel m i) a).series else 0
    have all (j : Fin (h+1)) : j.val*s ≠ n := fun he => div ⟨j.val,he.symm.trans (mul_comm _ _)⟩
    simp_rw [all,if_false,sum_const_zero]
    unfold WindowFactorExpansion.weight
    change copyScalar (rayLabel m i) a * PowerSeries.coeff n
      (V s (copySeed (rayLabel m i) a).series) = 0
    rw [V,PowerSeries.coeff_mk,if_neg div,mul_zero]

/-- The arithmetic degree vector is forced by the local choices.
When its sum is the target it is the one surviving summand. -/
theorem sum_matching_degrees {ι : Type} [Fintype ι] (degree : ι → ℕ)
    (value : ι → K) (h : ℕ) :
    (∑ n : ι → Fin (h+1), if (∑ i, (n i).val) = h then
      ∏ j, if degree j = (n j).val then value j else 0 else 0) =
      if (∑ i, degree i) = h then ∏ j, value j else 0 := by
  by_cases hit : (∑ i, degree i) = h
  · rw [if_pos hit]
    let n (j : ι) : Fin (h+1) :=
      ⟨degree j, Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq hit)⟩
    rw [sum_eq_single_of_mem n (mem_univ n)]
    · simp [n,hit]
    · intro a _ ne
      split
      · have bad : ∃ j, degree j ≠ (a j).val := by
          by_contra! same
          exact ne (funext fun j => Fin.ext (same j).symm)
        obtain ⟨j,hj⟩ := bad
        exact prod_eq_zero (mem_univ j) (if_neg hj)
      · rfl
  · rw [if_neg hit]
    apply sum_eq_zero
    intro n _
    split
    · rename_i hn
      have bad : ∃ j, degree j ≠ (n j).val := by
        by_contra! same
        exact hit ((sum_congr rfl fun j _ => same j).trans hn)
      obtain ⟨j,hj⟩ := bad
      exact prod_eq_zero (mem_univ j) (if_neg hj)
    · rfl

theorem rayWordCoefficient (h : ℕ) (hN : h ≤ N)
    (shape : ∀ j d t, t ∈ (e j).terms d ↔ (e j).smooth t ≤ d) :
    PowerSeries.coeff h (MvPolynomial.aeval g (rayMonomial m)) =
      ∑ a : RayWord (e := e) (m := m) (N := N) h, a.weight := by
  rw [rayMonomial_aeval,coefficientByBoundedDegrees]
  let B := RayData (e := e) (m := m) (N := N) h
  let value (a : B) (j : RayCopy m) :=
    copyScalar (rayLabel m j) (a j).1 *
      PowerSeries.coeff (a j).2.val (copySeed (rayLabel m j) (a j).1).series
  let deg (a : B) (j : RayCopy m) := (a j).2.val * copyDilation (rayLabel m j) (a j).1
  have work (n : RayCopy m → Fin (h+1)) :
      (if (∑ i, (n i).val) = h then ∏ i : RayCopy m,
        PowerSeries.coeff (n i).val (g (.inr i.1)) else 0) =
      ∑ a : B, if (∑ i, (n i).val) = h then
        ∏ j, if deg a j = (n j).val then value a j else 0 else 0 := by
    by_cases valid : (∑ i, (n i).val) = h
    · simp only [if_pos valid]
      simp_rw [rayFactorCoefficient e _ _ h (Nat.le_of_lt_succ (Fin.isLt _)) hN shape]
      exact Fintype.prod_sum _
    · simp [valid]
  simp_rw [work]
  rw [sum_comm]
  simp_rw [sum_matching_degrees]
  have remove : (∑ a : B, if (∑ j, deg a j) = h then ∏ j, value a j else 0) =
      ∑ a ∈ (univ : Finset B).filter (fun a => IsRayWord h a), ∏ j, value a j := by
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases hd : (∑ j, deg a j) = h
    · rw [if_pos hd]
      by_cases good : IsRayWord h a
      · rw [if_pos good]
      · rw [if_neg good]
        by_contra nz
        apply good
        refine ⟨?_,?_,hd⟩
        · intro j bad
          exact nz (prod_eq_zero (mem_univ j) (by simp [value,bad]))
        · intro j bad
          exact nz (prod_eq_zero (mem_univ j) (by simp [value,bad]))
    · rw [if_neg hd,if_neg (fun good => hd good.degree)]
  exact remove.trans (sum_subtype _ (fun x => by simp) _)

end ArticleI.Manuscript.WindowRawArrays
