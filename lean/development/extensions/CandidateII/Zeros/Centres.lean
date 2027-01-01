import CandidateII.Zeros.Criterion
import CandidateII.Zeros.Labels

/-!
# Proposition 6.5: the exceptional points for all labels (Article II, label `profiles:centres`)

There is a finite set `ℰ` of points such that the family `F(x^n)`, `n ≥ 1`, `(n,q) = 1`, is algebraically dependent
exactly when `x^h ∈ ℰ` for some `h ≥ 1` prime to `q`; the same set works for all labelled argument derivatives.

* `exceptional a H N₁ N₂`: the points `y` with `P_{b₋}(y^i) = 0` for some `1 ≤ i ≤ N₁` at which the rows of `T_H(y)` with
  labels at most `N₂`, prime to `q`, are linearly dependent.
* `exceptional_finite`: this set is finite, since `P_{b₋} ≠ 0`.
* `not_fullRowRank_iff`: with `N₁ = D₀`, `N₂ = C₀ D₀` (`CandidateII.Zeros.Labels`), the rows of `T_H(x)` are dependent
  exactly when `x^h` is in this set for some `h ≥ 1` prime to `q`.
* `exceptionalSet`: the set for the explicit constants `ratioBound`, `stepBound`, `denomBound`.
* `proposition_6_5`: the proposition. `values` needs deep independence for values only.
* `exceptional_points_locallyFinite`: in a disc `|x| ≤ r < 1` there are finitely many points `x` with `x^h ∈ ℰ` for
  some `h ≥ 1`.
* `mem_exceptional_iff_rank`: membership in `ℰ` is a rank condition on an explicit finite matrix of polynomials.

Difference: "computable" is not formalized as a statement about algorithms. What is proved is the explicit description of
`ℰ` by finitely many polynomials with coefficients in `K` and by the constants above.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Zeros

open II105 II195 II222 II228 II229 Finset
open scoped Classical

section Set
variable {K : Type} [Field K] [Algebra K ℂ] {q m M : ℕ} (a : Alphabet K q m M)

/-- A nonzero relation between the rows of `T_H(y)` with labels at most `N`, prime to `q`. -/
def ShortRelation (H N : ℕ) (y : K) : Prop :=
  ∃ u : ℕ →₀ K, u ≠ 0 ∧ (∀ n ∈ u.support, 0 < n ∧ n.Coprime q ∧ n ≤ N) ∧ transportMap a y H u = 0

/-- The points `y` with `P_{b₋}(y^i) = 0` for some `1 ≤ i ≤ N₁` such that the rows of `T_H(y)` with labels at most
`N₂` prime to `q` are linearly dependent. -/
def exceptional (H N₁ N₂ : ℕ) : Set K :=
  {y | disk y ∧ (∃ i, 0 < i ∧ i ≤ N₁ ∧ (merged a H (m ^ H)).eval (y ^ i) = 0) ∧ ShortRelation a H N₂ y}

theorem exceptional_finite (lo : a.A m ≠ 0) (H N₁ N₂ : ℕ) : (exceptional a H N₁ N₂).Finite := by
  have fin : (⋃ i ∈ Icc 1 N₁, {y : K | ((merged a H (m ^ H)).comp (Polynomial.X ^ i)).IsRoot y}).Finite := by
    refine (Icc 1 N₁).finite_toSet.biUnion (fun i hi => Polynomial.finite_setOfPred_isRoot ?_)
    have pi : 0 < i := (mem_Icc.mp (mem_coe.mp hi)).1
    rw [← Polynomial.expand_eq_comp_X_pow, Polynomial.expand_ne_zero pi]
    exact II229.minimum a lo H
  refine fin.subset ?_
  rintro y ⟨-, ⟨i, pi, hi, h⟩, -⟩
  refine Set.mem_biUnion (x := i) (mem_coe.mpr (mem_Icc.mpr ⟨pi, hi⟩)) ?_
  simpa [Polynomial.IsRoot, Polynomial.eval_comp] using h

/-- **The exceptional points for the rows of `T_H`**: the rows of `T_H(x)` with labels prime to `q` are dependent exactly
when some power `x^h`, `h ≥ 1` prime to `q`, lies in the finite set. -/
theorem not_fullRowRank_iff {H C s D : ℕ} (b : LabelBounds a H C s D) {x : K} (hx : disk x) :
    ¬ FullRowRank a x H ↔ ∃ h, 0 < h ∧ h.Coprime q ∧
      x ^ h ∈ exceptional a H (D * (m ^ H) ^ s) (C * (D * (m ^ H) ^ s)) := by
  constructor
  · intro nf
    unfold FullRowRank at nf
    push Not at nf
    obtain ⟨u, hu, z, ne⟩ := nf
    obtain ⟨h, ph, hq, hd, ⟨n₀, h0, small, z0⟩, big⟩ := relation_labels a b hx hu ne z
    have inj : Function.Injective (fun n : ℕ => h * n) := fun i j e => Nat.eq_of_mul_eq_mul_left ph e
    let v : ℕ →₀ K := u.comapDomain (fun n => h * n) inj.injOn
    have hv : v.mapDomain (fun n => h * n) = u := by
      apply Finsupp.mapDomain_comapDomain _ inj
      intro n hn
      obtain ⟨k, hk⟩ := hd n (mem_coe.mp hn)
      exact ⟨k, hk.symm⟩
    have hsupp (n : ℕ) (hn : n ∈ v.support) : h * n ∈ u.support := by
      rw [Finsupp.mem_support_iff] at hn ⊢
      exact hn
    refine ⟨h, ph, hq, disk_pow hx h ph, ?_, v, ?_, ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := hd n₀ h0
      have pi : 0 < i := Nat.pos_of_ne_zero (by
        rintro rfl
        exact absurd (hu _ h0).1 (by simp))
      exact ⟨i, pi, Nat.le_of_mul_le_mul_left small ph, by rwa [← pow_mul]⟩
    · intro v0
      rw [v0, Finsupp.mapDomain_zero] at hv
      exact ne hv.symm
    · intro n hn
      have h1 := hu _ (hsupp n hn)
      exact ⟨Nat.pos_of_mul_pos_left h1.1, Nat.Coprime.coprime_dvd_left (Dvd.intro_left h rfl) h1.2,
        Nat.le_of_mul_le_mul_left (big _ (hsupp n hn)) ph⟩
    · apply Finsupp.mapDomain_injective inj
      rw [← transportMap_scale, Finsupp.mapDomain_zero, hv, z]
  · rintro ⟨h, ph, hq, -, -, v, nv, hv, z⟩ full
    have inj : Function.Injective (fun n : ℕ => h * n) := fun i j e => Nat.eq_of_mul_eq_mul_left ph e
    have h1 : v.mapDomain (fun n => h * n) = 0 := by
      refine full _ ?_ ?_
      · intro n hn
        obtain ⟨k, hk, rfl⟩ := mem_image.mp (Finsupp.mapDomain_support hn)
        exact ⟨Nat.mul_pos ph (hv k hk).1, hq.mul_left (hv k hk).2.1⟩
      · rw [transportMap_scale, z, Finsupp.mapDomain_zero]
    exact nv (Finsupp.mapDomain_injective inj (h1.trans Finsupp.mapDomain_zero.symm))

/-- `D₀ = lcm(denominators) · b₋^s`. -/
def leastLabelBound (H : ℕ) : ℕ := denomBound a H * (m ^ H) ^ stepBound a H

/-- `C₀ D₀`, the bound for the labels. -/
def labelBound (H : ℕ) : ℕ := ratioBound a H * leastLabelBound a H

/-- The set `ℰ` of Proposition 6.5 at the depth `H`, with explicit constants. -/
def exceptionalSet (H : ℕ) : Set K := exceptional a H (leastLabelBound a H) (labelBound a H)

/-- **Local finiteness** (remark after Proposition 6.5). For a finite set `E` of points and `r < 1` there are finitely
many `x` with `|x| ≤ r` and `x^h ∈ E` for some `h ≥ 1`. -/
theorem exceptional_points_locallyFinite {E : Set K} (fin : E.Finite) (pts : ∀ y ∈ E, disk y) {r : ℝ}
    (hr : r < 1) : {x : K | ‖algebraMap K ℂ x‖ ≤ r ∧ ∃ h, 0 < h ∧ x ^ h ∈ E}.Finite := by
  by_cases h0 : r ≤ 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro x ⟨hx, h, ph, hE⟩
    have h1 := (pts _ hE).1
    rw [map_pow, norm_pow] at h1
    have h2 : ‖algebraMap K ℂ x‖ = 0 := le_antisymm (hx.trans h0) (norm_nonneg _)
    rw [h2, zero_pow ph.ne'] at h1
    exact (lt_irrefl _ h1).elim
  push Not at h0
  have fib (y : K) (hy : y ∈ E) : {x : K | ‖algebraMap K ℂ x‖ ≤ r ∧ ∃ h, 0 < h ∧ x ^ h = y}.Finite := by
    have py := (pts y hy).1
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one py hr
    have fin : (⋃ h ∈ Icc 1 N, {x : K | (Polynomial.X ^ h - Polynomial.C y).IsRoot x}).Finite :=
      (Icc 1 N).finite_toSet.biUnion (fun h hh => Polynomial.finite_setOfPred_isRoot
        (Polynomial.X_pow_sub_C_ne_zero (mem_Icc.mp (mem_coe.mp hh)).1 y))
    refine fin.subset ?_
    rintro x ⟨hx, h, ph, rfl⟩
    refine Set.mem_biUnion (x := h) (mem_coe.mpr (mem_Icc.mpr ⟨ph, ?_⟩)) (by simp [Polynomial.IsRoot])
    by_contra! lt
    have h1 : ‖algebraMap K ℂ (x ^ h)‖ ≤ r ^ N := by
      rw [map_pow, norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hx h).trans (pow_le_pow_of_le_one h0.le hr.le lt.le)
    exact absurd hN (not_lt.mpr h1)
  refine (fin.biUnion fib).subset ?_
  rintro x ⟨hx, h, ph, hE⟩
  exact Set.mem_biUnion hE ⟨hx, h, ph, rfl⟩

end Set

section Rank
variable {K : Type} [Field K] [Algebra K ℂ] {q m M : ℕ} (a : Alphabet K q m M)

/-- The rows and columns of the finite matrix: the labels at most `N` prime to `q`. -/
def shortLabels (q N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun n => n.Coprime q)

/-- The matrix of polynomials with entry `P_{k/n}(z^n)` in the row `n` and the column `k`, for the labels
`n ≤ N` prime to `q` and the columns `k ≤ N M^H`. -/
def polyMatrix (H N : ℕ) : Matrix (shortLabels q N) (Icc 1 (N * M ^ H)) (Polynomial K) := fun n k =>
  if n.val ∣ k.val then (merged a H (k.val / n.val)).comp (Polynomial.X ^ n.val) else 0

omit [Algebra K ℂ] in
/-- There is a relation between the rows with labels at most `N` exactly when the rows of the finite matrix
`polyMatrix`, evaluated at `y`, are linearly dependent. -/
theorem shortRelation_iff (H N : ℕ) (y : K) :
    ShortRelation a H N y ↔ ¬ LinearIndependent K (fun n => (polyMatrix a H N).map (Polynomial.eval y) n) := by
  have entry (n : shortLabels q N) (k : Icc 1 (N * M ^ H)) :
      (polyMatrix a H N).map (Polynomial.eval y) n k = transportRow a y H n.val k.val := by
    have pn : 0 < n.val := (mem_Icc.mp (mem_filter.mp n.property).1).1
    rw [Matrix.map_apply, polyMatrix, transportRow_apply a y H pn]
    split <;> simp [Polynomial.eval_comp]
  have outside (n : ℕ) (hn : n ∈ shortLabels q N) (k : ℕ) (hk : k ∉ Icc 1 (N * M ^ H)) :
      transportRow a y H n k = 0 := by
    have pn := mem_Icc.mp (mem_filter.mp hn).1
    rw [transportRow_apply a y H pn.1]
    split
    · next hd =>
      obtain ⟨c, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left c pn.1]
      by_contra hne
      have hc : c ∈ (merged a H).support :=
        Finsupp.mem_support_iff.mpr (fun e => hne (by rw [e, Polynomial.eval_zero]))
      exact hk (mem_Icc.mpr ⟨Nat.mul_pos pn.1 (II229.valid a H c hc).1,
        Nat.mul_le_mul pn.2 (merged_le a H c hc)⟩)
    · rfl
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨u, ne, hu, z⟩
    have sub : u.support ⊆ shortLabels q N := fun n hn =>
      mem_filter.mpr ⟨mem_Icc.mpr ⟨(hu n hn).1, (hu n hn).2.2⟩, (hu n hn).2.1⟩
    obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.mpr ne
    refine ⟨fun n => u n.val, ?_, ⟨n, sub hn⟩, Finsupp.mem_support_iff.mp hn⟩
    funext k
    have h := DFunLike.congr_fun z k.val
    rw [transportMap_apply, Finsupp.zero_apply] at h
    rw [Finset.sum_apply, Pi.zero_apply, ← h]
    simp only [Pi.smul_apply, smul_eq_mul, entry]
    rw [Finset.sum_coe_sort (shortLabels q N) (fun n => u n * transportRow a y H n k.val)]
    exact (sum_subset sub (fun n _ hn => by rw [Finsupp.notMem_support_iff.mp hn, zero_mul])).symm
  · rintro ⟨g, hg, n, hn⟩
    let u : ℕ →₀ K := Finsupp.onFinset (shortLabels q N)
      (fun n => if h : n ∈ shortLabels q N then g ⟨n, h⟩ else 0)
      (fun n hn => by by_contra h; exact hn (dite_eq_right h))
    have hu (n : shortLabels q N) : u n.val = g n := by
      change (if h : n.val ∈ shortLabels q N then g ⟨n.val, h⟩ else 0) = _
      rw [dite_eq_left n.property]
    have sub : u.support ⊆ shortLabels q N := Finsupp.support_onFinset_subset
    refine ⟨u, fun e => hn (by rw [← hu, e, Finsupp.zero_apply]), fun n hn => ?_, ?_⟩
    · have h := mem_filter.mp (sub hn)
      exact ⟨(mem_Icc.mp h.1).1, h.2, (mem_Icc.mp h.1).2⟩
    · ext k
      rw [transportMap_apply, Finsupp.zero_apply,
        sum_subset sub (fun n _ hn => by rw [Finsupp.notMem_support_iff.mp hn, zero_mul])]
      by_cases hk : k ∈ Icc 1 (N * M ^ H)
      · have h := congrFun hg ⟨k, hk⟩
        rw [Finset.sum_apply, Pi.zero_apply] at h
        rw [← h, ← Finset.sum_coe_sort (shortLabels q N) (fun n => u n * transportRow a y H n k)]
        exact sum_congr rfl (fun n _ => by rw [Pi.smul_apply, smul_eq_mul, entry, hu])
      · exact sum_eq_zero (fun n hn => by rw [outside n hn k hk, mul_zero])

/-- **Finite algebraic description of `ℰ`**: `y ∈ ℰ` when `0 < |y| < 1`, `y` is a root of the polynomial
`∏_{i ≤ D₀} P_{b₋}(z^i)`, and the rows of an explicit finite matrix of polynomials are dependent at `y`. -/
theorem mem_exceptional_iff_rank (H N₁ N₂ : ℕ) (y : K) :
    y ∈ exceptional a H N₁ N₂ ↔ disk y ∧
      (∏ i ∈ Icc 1 N₁, (merged a H (m ^ H)).comp (Polynomial.X ^ i)).eval y = 0 ∧
      ¬ LinearIndependent K (fun n => (polyMatrix a H N₂).map (Polynomial.eval y) n) := by
  rw [← shortRelation_iff, Polynomial.eval_prod, prod_eq_zero_iff]
  simp only [exceptional, Set.mem_ofPred_eq, mem_Icc, Polynomial.eval_comp, Polynomial.eval_pow,
    Polynomial.eval_X, Nat.succ_le_iff, and_assoc]

end Rank

section Proposition
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] [IsAlgClosed K] {q m M : ℕ}

/-- `ℰ` is an exceptional set for a family of observations: finite, contained in the points, and the family at a point
`x` is dependent exactly when `x^h ∈ ℰ` for some `h ≥ 1` prime to `q`. -/
structure IsExceptional (q : ℕ) (E : Set K) (dependent : K → Prop) : Prop where
  finite : E.Finite
  points : ∀ y ∈ E, disk y
  iff : ∀ x : K, disk x → (dependent x ↔ ∃ h, 1 ≤ h ∧ h.Coprime q ∧ x ^ h ∈ E)

/-- **Proposition 6.5, first assertion**, with the explicit set: for `H` as in Theorem 6.1 and under deep independence
for values, the values `F(x^n)`, `n ≥ 1`, `(n,q) = 1`, are algebraically dependent over `K` exactly when `x^h ∈ ℰ` for
some `h ≥ 1` prime to `q`. -/
theorem exceptional_values (e : Equation K q m M) (deep : DeepValues e) {H : ℕ} (bound : Bound e.a H) :
    IsExceptional q (exceptionalSet e.a H)
      (fun x => ¬ AlgebraicIndependent K (fun n : Lab q => jets e.f (x ^ n.val) 0)) where
  finite := exceptional_finite e.a e.lo_ne _ _ _
  points y hy := hy.1
  iff x hx := by
    rw [values_iff e deep bound hx]
    exact not_fullRowRank_iff e.a (labelBounds e.a e.lo_ne e.hi_ne H) hx

/-- **Proposition 6.5, second assertion**: the same set for the family of all labelled argument derivatives
`(θ^j F)(x^n)`, under deep independence for all orders. -/
theorem exceptional_jets (e : Equation K q m M) (deep : DeepJets e) {H : ℕ} (bound : Bound e.a H) :
    IsExceptional q (exceptionalSet e.a H)
      (fun x => ¬ AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ z.1.val) z.2)) where
  finite := exceptional_finite e.a e.lo_ne _ _ _
  points y hy := hy.1
  iff x hx := by
    rw [jets_iff e deep bound hx]
    exact not_fullRowRank_iff e.a (labelBounds e.a e.lo_ne e.hi_ne H) hx

/-- **Proposition 6.5** (exceptional points for all labels). For an equation of Section 6 there is one finite set `ℰ` of
points such that, under deep independence for values, the family `F(x^n)`, `n ≥ 1`, `(n,q) = 1`, is algebraically
dependent over `K` exactly when `x^h ∈ ℰ` for some `h ≥ 1` prime to `q`; and, under deep independence for all orders, the
same holds with the same set for the family `(θ^j F)(x^n)`.

Difference: "computable" is replaced by the explicit description of `ℰ = exceptionalSet e.a H`
(`mem_exceptional_iff_rank`); no algorithm is formalized. -/
theorem proposition_6_5 (e : Equation K q m M) : ∃ E : Set K,
    (DeepValues e → IsExceptional q E
      (fun x => ¬ AlgebraicIndependent K (fun n : Lab q => jets e.f (x ^ n.val) 0))) ∧
    (DeepJets e → IsExceptional q E
      (fun x => ¬ AlgebraicIndependent K (fun z : Obs q => jets e.f (x ^ z.1.val) z.2))) := by
  obtain ⟨H, bound⟩ := exists_bound e.a e.two_le e.lt e.lo_ne e.hi_ne
  exact ⟨exceptionalSet e.a H, fun deep => exceptional_values e deep bound,
    fun deep => exceptional_jets e deep bound⟩

end Proposition

end CandidateII.Zeros
