import Mathlib

/-!
# Koszul relations and a determinant congruence (mult.tex 318–341)

For a sequence `y` whose initial segments are regular, every `v` with `∑ vᵢ yᵢ = 0` lies in the span
of the Koszul relations `yⱼ eᵢ − yᵢ eⱼ`. If `U y = V y` and every entry of `V y` lies in an ideal `J`,
then `det U ≡ det V (mod J)`.
-/

namespace A186

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The Koszul relations of `y`. -/
def kos (y : Fin n → R) : Submodule R (Fin n → R) :=
  Submodule.span R (Set.range fun ij : Fin n × Fin n =>
    Pi.single ij.1 (y ij.2) - Pi.single ij.2 (y ij.1))

/-- Initial segment ideal `(y_i : i < k)`. -/
def seg (y : Fin n → R) (k : Fin n) : Ideal R :=
  Ideal.span (Set.range fun i : {i : Fin n // i < k} => y i.1)

lemma dot_single (y : Fin n → R) (i : Fin n) (a : R) :
    ∑ t, (Pi.single i a : Fin n → R) t * y t = a * y i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro t _ ht
    simp [Pi.single_apply, ht]
  · simp

lemma dot_kos (y : Fin n → R) {v : Fin n → R} (hv : v ∈ kos y) : ∑ i, v i * y i = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, dot_single]
    ring
  | zero => simp
  | add x w _ _ hx hw => simp [add_mul, Finset.sum_add_distrib, hx, hw]
  | smul a x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]

/-- Koszul `H₁` exactness for a sequence with regular initial segments. -/
theorem koszul (y : Fin n → R)
    (hreg : ∀ (k : Fin n) (f : R), y k * f ∈ seg y k → f ∈ seg y k)
    (v : Fin n → R) (hv : ∑ i, v i * y i = 0) : v ∈ kos y := by
  suffices h : ∀ k : ℕ, ∀ v : Fin n → R, (∀ i : Fin n, k ≤ i.val → v i = 0) →
      ∑ i, v i * y i = 0 → v ∈ kos y from h n v (fun i hi => absurd i.2 (by omega)) hv
  intro k
  induction k with
  | zero =>
    intro v hv0 _
    have : v = 0 := funext fun i => hv0 i (Nat.zero_le _)
    rw [this]
    exact zero_mem _
  | succ k ih =>
    intro v hv0 hvy
    by_cases hk : n ≤ k
    · exact ih v (fun i hi => absurd i.2 (by omega)) hvy
    push Not at hk
    set kk : Fin n := ⟨k, hk⟩ with hkk
    have hrest : ∀ i : Fin n, ¬ i < kk → i ≠ kk → v i = 0 := by
      intro i h1 h2
      apply hv0
      have : kk.val ≠ i.val := fun h => h2 (Fin.ext h.symm)
      simp only [Fin.lt_def, not_lt, hkk] at h1 this
      omega
    have hmem : y kk * v kk ∈ seg y kk := by
      have key : ∀ i, v i * y i = (if i = kk then v kk * y kk else 0) +
          (if i < kk then v i * y i else 0) := by
        intro i
        by_cases h1 : i = kk
        · subst h1; simp
        · by_cases h2 : i < kk
          · simp [h1, h2]
          · simp [h1, h2, hrest i h2 h1]
      have hsplit : ∑ i, v i * y i = v kk * y kk + ∑ i : {i : Fin n // i < kk}, v i.1 * y i.1 := by
        rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true]
        congr 1
        rw [← Finset.sum_filter]
        exact Finset.sum_subtype _ (by simp) (fun i => v i * y i)
      have : y kk * v kk = -∑ i : {i : Fin n // i < kk}, v i.1 * y i.1 := by
        rw [mul_comm]
        exact eq_neg_of_add_eq_zero_left (hsplit ▸ hvy)
      rw [this]
      refine neg_mem (Ideal.sum_mem _ fun i _ => ?_)
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hreg kk _ hmem)
    set w : Fin n → R := ∑ i : {i : Fin n // i < kk}, c i • (Pi.single i.1 (y kk) - Pi.single kk (y i.1))
      with hw
    have hwk : w ∈ kos y := Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i.1, kk), rfl⟩)
    have hv' : v + w ∈ kos y := by
      refine ih _ (fun i hi => ?_) ?_
      · simp only [Pi.add_apply, hw, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases hik : i = kk
        · subst hik
          have : ∀ j : {j : Fin n // j < kk}, (Pi.single j.1 (y kk) : Fin n → R) kk = 0 :=
            fun j => Pi.single_eq_of_ne (ne_of_gt j.2) _
          simp only [this, zero_sub, Pi.single_eq_same, mul_neg, Finset.sum_neg_distrib]
          rw [← hc]
          simp [smul_eq_mul, add_neg_cancel]
        · have hi' : k + 1 ≤ i.val := by
            have : i.val ≠ k := fun h => hik (Fin.ext h)
            omega
          rw [hv0 i hi', zero_add]
          refine Finset.sum_eq_zero fun j _ => ?_
          have h1 : i ≠ j.1 := by
            intro h
            have := j.2
            rw [← h, Fin.lt_def] at this
            simp only [hkk] at this
            omega
          rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hik, sub_zero, mul_zero]
      · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hvy, dot_kos y hwk, add_zero]
    have := sub_mem hv' hwk
    rwa [add_sub_cancel_right] at this

/-- Cofactor form of the Koszul relation (mult.tex 333–341). -/
lemma cofactor (W : Matrix (Fin n) (Fin n) R) (k : Fin n) (J : Ideal R) (y : Fin n → R)
    (hW : ∀ l, l ≠ k → ∑ t, W l t * y t ∈ J) (i j : Fin n) :
    (W.updateRow k (Pi.single i 1)).det * y j -
      y i * (W.updateRow k (Pi.single j 1)).det ∈ J := by
  set Wi := W.updateRow k (Pi.single i 1)
  have h1 : (adjugate Wi *ᵥ (Wi *ᵥ y)) j = Wi.det * y j := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul]
  have h2 : adjugate Wi j k = (W.updateRow k (Pi.single j 1)).det := by
    rw [adjugate_apply]
    congr 1
    ext a b
    by_cases hak : a = k
    · subst hak
      simp
    · simp [updateRow_ne hak, Wi]
  have h3 : (adjugate Wi *ᵥ (Wi *ᵥ y)) j - adjugate Wi j k * y i ∈ J := by
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hk : (Wi *ᵥ y) k = y i := by
      simp [Wi, mulVec, dotProduct, dot_single]
    rw [hk, add_sub_cancel_left]
    refine Ideal.sum_mem _ fun l hl => Ideal.mul_mem_left _ _ ?_
    have hlk : l ≠ k := Finset.ne_of_mem_erase hl
    simp only [Wi, mulVec, dotProduct, updateRow_ne hlk]
    exact hW l hlk
  rw [h1, h2] at h3
  rw [mul_comm (y i)]
  exact h3

/-- If `U y = V y` and every entry of `V y` lies in `J`, then `det U ≡ det V (mod J)`. -/
theorem det_congr (y : Fin n → R)
    (hreg : ∀ (k : Fin n) (f : R), y k * f ∈ seg y k → f ∈ seg y k)
    (J : Ideal R) (U V : Matrix (Fin n) (Fin n) R) (hUV : U *ᵥ y = V *ᵥ y)
    (hV : ∀ l, (V *ᵥ y) l ∈ J) : V.det - U.det ∈ J := by
  have hU : ∀ l, (U *ᵥ y) l ∈ J := fun l => hUV ▸ hV l
  let W : ℕ → Matrix (Fin n) (Fin n) R := fun k => Matrix.of fun l => if l.val < k then V l else U l
  have hW0 : W 0 = U := by ext l t; simp [W]
  have hWn : W n = V := by ext l t; simp [W, l.2]
  have hrow : ∀ k l, ∑ t, W k l t * y t ∈ J := by
    intro k l
    by_cases h : l.val < k
    · simpa [W, h, mulVec, dotProduct] using hV l
    · simpa [W, h, mulVec, dotProduct] using hU l
  have hstep : ∀ k : ℕ, k < n → (W (k + 1)).det - (W k).det ∈ J := by
    intro k hk
    set kk : Fin n := ⟨k, hk⟩ with hkk
    have e1 : W (k + 1) = (W k).updateRow kk (V kk) := by
      ext l t
      by_cases hl : l = kk
      · subst hl; simp [W, hkk]
      · have : l.val ≠ k := fun h => hl (Fin.ext h)
        simp only [W, updateRow_ne hl, of_apply]
        by_cases h : l.val < k
        · simp [h, show l.val < k + 1 by omega]
        · simp [h, show ¬ l.val < k + 1 by omega]
    have e2 : W k = (W k).updateRow kk (U kk) := by
      ext l t
      by_cases hl : l = kk
      · subst hl; simp [W, hkk]
      · simp [updateRow_ne hl]
    let T : Submodule R (Fin n → R) :=
      { carrier := {v | ((W k).updateRow kk v).det ∈ J}
        add_mem' := by
          intro a b ha hb
          simp only [Set.mem_setOf_eq, det_updateRow_add] at ha hb ⊢
          exact add_mem ha hb
        zero_mem' := by
          simp only [Set.mem_setOf_eq]
          have := det_updateRow_smul (W k) kk (0 : R) (0 : Fin n → R)
          rw [zero_smul, zero_mul] at this
          rw [this]
          exact zero_mem _
        smul_mem' := by
          intro c v hv
          simp only [Set.mem_setOf_eq, det_updateRow_smul] at hv ⊢
          exact Ideal.mul_mem_left _ _ hv }
    have hkos : kos y ≤ T := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i, j⟩, rfl⟩
      show ((W k).updateRow kk (Pi.single i (y j) - Pi.single j (y i))).det ∈ J
      have hi : Pi.single i (y j) = y j • (Pi.single i 1 : Fin n → R) := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      have hj : Pi.single j (y i) = y i • (Pi.single j 1 : Fin n → R) := by
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
      rw [hi, hj, sub_eq_add_neg, det_updateRow_add, ← neg_smul, det_updateRow_smul,
        det_updateRow_smul, mul_comm (y j), neg_mul, ← sub_eq_add_neg]
      exact cofactor (W k) kk J y (fun l _ => hrow k l) i j
    have hdiff : V kk - U kk ∈ kos y := by
      refine koszul y hreg _ ?_
      have := congrFun hUV kk
      simp only [mulVec, dotProduct] at this
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, this, sub_self]
    have := hkos hdiff
    simp only [T, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_setOf_eq] at this
    have e3 : (W k).det = ((W k).updateRow kk (U kk)).det := congrArg det e2
    rw [e1, e3]
    have hsub : V kk = (V kk - U kk) + U kk := by abel
    rw [hsub, det_updateRow_add, add_sub_cancel_right]
    exact this
  have := Finset.sum_range_sub (fun k => (W k).det) n
  rw [hW0, hWn] at this
  rw [← this]
  exact Ideal.sum_mem _ fun k hk => hstep k (Finset.mem_range.mp hk)

end A186
