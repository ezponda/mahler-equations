import CandidateI.Trace.Cones

/-!
# Lists with one seed

`column θ B` is the list whose `i`-th symbol has the single entry `B i`, at the seed `θ`. For the
entries `1/(1 − ∑_k X^{e_k})` the limiting support is the convex hull of the points `x(s(e_k))`
(`geo_limiting`) and the trace at `p` is the convex hull of those with `p ∤ s(e_k)` (`geo_trace`);
the function of such a symbol is the solution of `f = Θ + ∑_k f(z^{s(e_k)})` (`action_geo`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto Finset CandidateI.Thin CandidateI.Thin.Final
open I4Base.Operators
open scoped Classical

namespace CandidateI.Trace.Entries
noncomputable section

open CandidateI.Trace.Cones

variable {S : Alphabet}

/-- The list whose `i`-th symbol has the single entry `B i`, at the seed `θ`. -/
def column (θ : Option Label) {I : Type} (B : I → RowRing S) :
    I → (({θ} : Labels) : Type) → RowRing S := fun i _ => B i

theorem listSupport_column (θ : Option Label) {I : Type} (B : I → RowRing S) :
    listSupport (column θ B) = {s | ∃ i a, MvPowerSeries.coeff a (B i) ≠ 0 ∧ s = index S a} := by
  ext s
  constructor
  · rintro ⟨i, _, a, h, e⟩
    exact ⟨i, a, h, e⟩
  · rintro ⟨i, a, h, e⟩
    exact ⟨i, ⟨θ, Finset.mem_singleton_self θ⟩, a, h, e⟩

/-- The limiting support of a list of two symbols. -/
theorem limiting_pair (θ : Option Label) (B : Bool → RowRing S) :
    limitingSupport (column θ B) = limitingSupport (column θ fun _ : Unit => B false) ∪
      limitingSupport (column θ fun _ : Unit => B true) := by
  simp only [limitingSupport_eq]
  rw [← Fam.limSupport_union]
  congr 1
  ext s
  simp only [listSupport_column, Set.mem_union, Set.mem_ofPred_eq, Bool.exists_bool,
    exists_const]

theorem trace_pair (θ : Option Label) (B : Bool → RowRing S) (p : ℕ) :
    trace (column θ B) p = trace (column θ fun _ : Unit => B false) p ∪
      trace (column θ fun _ : Unit => B true) p := by
  ext x
  have h : x ∈ limitingSupport (column θ B) ↔
      x ∈ limitingSupport (column θ fun _ : Unit => B false) ∨
        x ∈ limitingSupport (column θ fun _ : Unit => B true) := by
    rw [limiting_pair]
    exact Iff.rfl
  simp only [trace, Set.mem_ofPred_eq, Set.mem_union, h]
  tauto

/-- The face `y_p = 0` of the hull of finitely many points with nonnegative `p`-coordinate is the
hull of those with vanishing `p`-coordinate. -/
theorem hull_face {m : ℕ} (v : Fin m → (S → ℝ)) (p : S) (h0 : ∀ k, 0 ≤ v k p) :
    convexHull ℝ (Set.range v) ∩ {y | y p = 0} = convexHull ℝ (v '' {k | v k p = 0}) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (convexHull_mono (Set.image_subset_range _ _)) ?_)
  · rintro y ⟨hy, hyp⟩
    obtain ⟨w, hw0, hw1, rfl⟩ := Cons.hull_sub _ hy
    have hsum : ∑ k, w k * v k p = 0 := by
      have h := hyp
      simp only [Set.mem_ofPred_eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
      exact h
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hw0 k) (h0 k))).mp hsum
    let J : Finset (Fin m) := univ.filter fun k => w k ≠ 0
    have e1 : ∑ k ∈ J, w k = 1 := by
      rw [← hw1]
      exact Finset.sum_filter_ne_zero _
    have e2 : ∑ k ∈ J, w k • v k = ∑ k, w k • v k := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have : w k = 0 := by
        by_contra h
        exact hk (Finset.mem_filter.mpr ⟨mem_univ k, h⟩)
      rw [this, zero_smul]
    rw [← e2]
    refine (convex_convexHull ℝ _).sum_mem (fun k _ => hw0 k) e1 fun k hk => ?_
    refine subset_convexHull ℝ _ ⟨k, ?_, rfl⟩
    exact (mul_eq_zero.mp (hz k (mem_univ k))).resolve_left (Finset.mem_filter.mp hk).2
  · refine convexHull_min ?_ (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : S => ℝ) p)).convex
    rintro _ ⟨k, hk, rfl⟩
    exact hk

/-- `x(s)_p = 0` exactly when `p ∤ s`. -/
theorem xvec_eq_zero (hs : PrimeSet S) {s : ℕ} (h2 : 2 ≤ s) (p : S) :
    Fam.xvec S s p = 0 ↔ ¬ (p : ℕ) ∣ s := by
  have hl : Real.log (s : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < s by omega))).ne'
  unfold Fam.xvec
  rw [div_eq_zero_iff, or_iff_left hl, mul_eq_zero, or_iff_left (Fam.prime_pos hs p).ne',
    Nat.cast_eq_zero, Nat.factorization_eq_zero_iff]
  constructor
  · rintro (h | h | h)
    · exact absurd (hs p p.2) h
    · exact h
    · omega
  · exact fun h => Or.inr (Or.inl h)

variable {m : ℕ}

/-- The support of the symbol `1/(1 − ∑_k X^{e_k})` at one seed: the products of powers of the
`s(e_k)`. -/
theorem geo_list (hs : PrimeSet S) (θ : Option Label) {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) :
    listSupport (column θ fun _ : Unit => geo e) =
      {s | ∃ n : Fin m → ℕ, s = ∏ k, index S (e k) ^ n k} := by
  rw [listSupport_column]
  ext s
  constructor
  · rintro ⟨_, a, h, rfl⟩
    obtain ⟨n, rfl⟩ := (geo_support hs he a).mp h
    exact ⟨n, Cons.index_sum_smul _ _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨(), _, (geo_support hs he _).mpr ⟨n, rfl⟩, (Cons.index_sum_smul _ _ _).symm⟩

/-- `Λ` for the symbol `1/(1 − ∑_k X^{e_k})`: the hull of the points `x(s(e_k))`. -/
theorem geo_limiting (hs : PrimeSet S) (θ : Option Label) {e : Fin m → S →₀ ℕ}
    (he : ∀ k, e k ≠ 0) :
    limitingSupport (column θ fun _ : Unit => geo e) =
      convexHull ℝ (Set.range fun k => Fam.xvec S (index S (e k))) := by
  rw [limitingSupport_eq, geo_list hs θ he,
    ← limSupport_cone hs (fun k => index S (e k)) (fun k => Cons.two_le_index hs (he k)) one_ne_zero]
  simp only [mul_one]

/-- The trace at `p ∈ S` for the symbol `1/(1 − ∑_k X^{e_k})`: the hull of the points `x(s(e_k))`
with `p ∤ s(e_k)`. -/
theorem geo_trace (hs : PrimeSet S) (θ : Option Label) {e : Fin m → S →₀ ℕ}
    (he : ∀ k, e k ≠ 0) (p : S) :
    trace (column θ fun _ : Unit => geo e) p =
      convexHull ℝ ((fun k => Fam.xvec S (index S (e k))) '' {k | ¬ (p : ℕ) ∣ index S (e k)}) := by
  have h2 := fun k => Cons.two_le_index hs (he k)
  have h := hull_face (fun k => Fam.xvec S (index S (e k))) p fun k =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Fam.prime_pos hs p).le)
      (Real.log_nonneg (by exact_mod_cast (h2 k).trans' one_le_two))
  simp only [xvec_eq_zero hs (h2 _)] at h
  rw [← h, ← geo_limiting hs θ he]
  ext x
  simp only [trace, Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact and_congr_right fun _ => ⟨fun h => h p.2, fun h _ => h⟩

/-- A prime outside the alphabet: the trace is the whole limiting support. -/
theorem trace_outside {L : Labels} {I : Type} (A : I → L → RowRing S) {p : ℕ} (hp : p ∉ S) :
    trace A p = limitingSupport A :=
  Set.Subset.antisymm (fun _ h => h.1) fun _ hx => ⟨hx, fun h => absurd h hp⟩

/-- The solution of `f = Θ + ∑_k f(z^{s(e_k)})` with `f(0) = 0` has the symbol `1/(1 − ∑_k X^{e_k})`
at the seed `Θ`. -/
theorem action_geo (hs : PrimeSet S) (θ : Option Label) {e : Fin m → S →₀ ℕ}
    (he : ∀ k, e k ≠ 0) {F : Series} (hF0 : PowerSeries.constantCoeff F = 0)
    (hF : F = basisSeed θ + ∑ k, V (index S (e k)) F) :
    F = action hs (column θ (fun _ : Unit => geo e) ()) := by
  have h := Cons.action_single_eq hs (Finset.mem_singleton_self θ) he (fun _ => 1) (Q := geo e)
    (by rw [Cons.coe_stepsOp, mul_comm]; simpa using geo_mul he) hF0 (by simpa using hF)
  rw [h]
  congr 1
  funext j
  simp [column, Finset.mem_singleton.mp j.2]

theorem column_regular (θ : Option Label) {I : Type} {B : I → RowRing S}
    (h : ∀ i, RegularOperator S (B i)) : ∀ i j, RegularOperator S (column θ B i j) :=
  fun i _ => h i

end
end CandidateI.Trace.Entries
