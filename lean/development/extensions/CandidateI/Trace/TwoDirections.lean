import CandidateI.Trace.Rays
import CandidateI.Thin.TraceScope
import CandidateI.Thin.TraceChoice

/-!
# Remark 9.4 (`thinscope`) (2): the segment, the trace point and the empty traces

Article I, `thin.tex`, Remark `thinscope` (2). Under the hypothesis of Corollary 8.3
(`twodirections`) every supported dilation is `s = w b^r b'^k`, or `s = w b^r` with a single base
(`Rays.support_form`). Then:
* `Λ` lies in the segment from `x(b)` to `x(b')` (in `{x(b)}` for a single base);
* the trace at a prime `ℓ ∣ b` lies in `{x(b')}`, and it is empty if `ℓ ∣ b'` or if there is a
  single base.

`scope_two` states this for a list with a common denominator; `scope_A1` for a list given by
equations under the hypothesis of Theorem A(1), for every choice of symbols of the functions.
Neither uses the external inputs (a), (b) of the article.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset I4Base.Operators
open CandidateI.Thin CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Trace.TwoDirections
noncomputable section

open CandidateI.Trace.Rays CandidateI.Trace.Cones

variable {S : Alphabet}

/-! ### From the form of the support to `Λ` and the traces -/

/-- Supported dilations `s = w b^r b'^k`, `1 ≤ w ≤ C`: `Λ` lies in the segment. -/
theorem limiting_two (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {b b' : ℕ} (hb : 2 ≤ b) (hb' : 2 ≤ b') {C : ℕ}
    (form : ∀ s ∈ listSupport A, ∃ w r k : ℕ, 1 ≤ w ∧ w ≤ C ∧ s = w * b ^ r * b' ^ k) :
    limitingSupport A ⊆ segment ℝ (Fam.xvec S b) (Fam.xvec S b') := by
  rw [limitingSupport_eq, ← limSupport_two hs hb hb']
  refine Fam.limSupport_sub_mul S hs (F := Finset.Icc 1 C) (fun f hf => ?_) fun t ht => ?_
  · have := (Finset.mem_Icc.mp hf).1
    omega
  · obtain ⟨w, r, k, h1, h2, rfl⟩ := form t ht
    exact ⟨b ^ r * b' ^ k, ⟨r, k, rfl⟩, w, Finset.mem_Icc.mpr ⟨h1, h2⟩, by ring⟩

/-- Supported dilations `s = w b^r`, `1 ≤ w ≤ C`: `Λ ⊆ {x(b)}`. -/
theorem limiting_one (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {b : ℕ} (hb : 2 ≤ b) {C : ℕ}
    (form : ∀ s ∈ listSupport A, ∃ w r : ℕ, 1 ≤ w ∧ w ≤ C ∧ s = w * b ^ r) :
    limitingSupport A ⊆ {Fam.xvec S b} := by
  rw [← segment_same ℝ (Fam.xvec S b)]
  refine limiting_two hs A hb hb (C := C) fun s h => ?_
  obtain ⟨w, r, h1, h2, rfl⟩ := form s h
  exact ⟨w, r, 0, h1, h2, by rw [pow_zero, mul_one]⟩

/-- A bounded support has no limit points. -/
theorem limiting_bounded {L : Labels} {I : Type} (A : I → L → RowRing S) {C : ℕ}
    (form : ∀ s ∈ listSupport A, s ≤ C) : limitingSupport A = ∅ := by
  rw [limitingSupport_eq]
  exact Fam.limSupport_finite S ((Set.finite_Iic C).subset form)

theorem trace_sub_limiting {L : Labels} {I : Type} (A : I → L → RowRing S) (ℓ : ℕ) :
    trace A ℓ ⊆ limitingSupport A := fun _ h => h.1

/-- **The trace at a prime `ℓ ∣ b`** lies in `{x(b')}`; it is empty if `ℓ ∣ b'`. Here `ℓ` is any
prime, in the alphabet or not. -/
theorem trace_two (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {b b' : ℕ} (hb : 2 ≤ b) (hb' : 2 ≤ b') {C : ℕ}
    (form : ∀ s ∈ listSupport A, ∃ w r k : ℕ, 1 ≤ w ∧ w ≤ C ∧ s = w * b ^ r * b' ^ k)
    {ℓ : ℕ} (pr : ℓ.Prime) (hℓ : ℓ ∣ b) :
    trace A ℓ ⊆ {Fam.xvec S b'} ∧ (ℓ ∣ b' → trace A ℓ = ∅) := by
  by_cases hS : ℓ ∈ S
  · refine Scope.trace_two_bases hs A hb hb' hS hℓ (Finset.Icc 1 C) (fun f hf => ?_) fun t ht => ?_
    · have := (Finset.mem_Icc.mp hf).1
      omega
    · obtain ⟨w, r, k, h1, h2, h⟩ := form t ht
      exact ⟨w, Finset.mem_Icc.mpr ⟨h1, h2⟩, r, k, h⟩
  · -- `ℓ` divides no supported dilation, so the base `b` does not occur
    have nd : ∀ s ∈ listSupport A, ¬ ℓ ∣ s := fun s h hd => by
      obtain ⟨h0, hsub⟩ := listSupport_smooth hs A s h
      exact hS (hsub (Nat.mem_primeFactors.mpr ⟨pr, hd, h0⟩))
    have form' : ∀ s ∈ listSupport A, ∃ w k : ℕ, 1 ≤ w ∧ w ≤ C ∧ s = w * b' ^ k ∧
        (ℓ ∣ b' → k = 0) := by
      intro s h
      obtain ⟨w, r, k, h1, h2, e⟩ := form s h
      have r0 : r = 0 := by
        by_contra hr
        exact nd s h (e ▸ ((hℓ.trans (dvd_pow_self b hr)).mul_left w).mul_right _)
      refine ⟨w, k, h1, h2, by rw [e, r0, pow_zero, mul_one], fun hd => ?_⟩
      by_contra hk
      exact nd s h (e ▸ (hd.trans (dvd_pow_self b' hk)).mul_left _)
    refine ⟨(trace_sub_limiting A ℓ).trans (limiting_one hs A hb' (C := C) fun s h => ?_),
      fun hd => ?_⟩
    · obtain ⟨w, k, h1, h2, e, -⟩ := form' s h
      exact ⟨w, k, h1, h2, e⟩
    · refine Set.subset_empty_iff.mp ((trace_sub_limiting A ℓ).trans
        (limiting_bounded A (C := C) fun s h => ?_).le)
      obtain ⟨w, k, -, h2, e, hk⟩ := form' s h
      rw [e, hk hd, pow_zero, mul_one]
      exact h2

/-- **A single base**: the trace at a prime `ℓ ∣ b` is empty. -/
theorem trace_one (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {b : ℕ} (hb : 2 ≤ b) {C : ℕ}
    (form : ∀ s ∈ listSupport A, ∃ w r : ℕ, 1 ≤ w ∧ w ≤ C ∧ s = w * b ^ r)
    {ℓ : ℕ} (pr : ℓ.Prime) (hℓ : ℓ ∣ b) : trace A ℓ = ∅ := by
  refine (trace_two hs A hb hb (C := C) (fun s h => ?_) pr hℓ).2 hℓ
  obtain ⟨w, r, h1, h2, rfl⟩ := form s h
  exact ⟨w, r, 0, h1, h2, by rw [pow_zero, mul_one]⟩

/-! ### Remark 9.4 (2) -/

/-- **Remark 9.4 (2)** (label `thinscope`), under the hypothesis of Corollary 8.3: `Q`, `Q(0) = 1`,
is a common denominator of the entries of the list and `supp Q` spans at most two dimensions over
`ℚ`. There are three cases.
* `Q = 1`: the support of the list is bounded and `Λ` is empty.
* A single base `b = s(a)`: every supported dilation is `w b^r`, `1 ≤ w ≤ C`; `Λ ⊆ {x(b)}`; the
  trace at every prime dividing `b` is empty.
* Two bases `b = s(a) ≠ b' = s(a')`: every supported dilation is `w b^r b'^k`, `1 ≤ w ≤ C`; `Λ` lies
  in the segment from `x(b)` to `x(b')`; at a prime `ℓ ∣ b` the trace lies in `{x(b')}`, at a prime
  `ℓ ∣ b'` in `{x(b)}`, and it is empty if `ℓ` divides both.
The vectors `a`, `a'` are primitive, on the extreme rays of the cone of `supp Q`, as in the proof of
Corollary 8.3.
Uses: none.
Difference: any common denominator `Q` with `Q(0) = 1`; the printed `Δ` is the least one. The case
`Q = 1`, in which there is no base, is separate. -/
theorem scope_two (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (Q : MvPolynomial S K) (one : constantCoeff Q = 1)
    (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * A i j = N)
    (hd : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ)))) ≤ 2) :
    (Q = 1 ∧ (∃ C : ℕ, ∀ s ∈ listSupport A, s ≤ C) ∧ limitingSupport A = ∅) ∨
    (∃ a : S →₀ ℕ, Primitive a ∧ (∃ d ≠ 0, d • a ∈ Q.support) ∧
      let b := index S a
      2 ≤ b ∧
      (∃ C : ℕ, ∀ s ∈ listSupport A, ∃ w r : ℕ, 1 ≤ w ∧ w ≤ C ∧ s = w * b ^ r) ∧
      limitingSupport A ⊆ {Fam.xvec S b} ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → trace A ℓ = ∅) ∨
    (∃ a a' : S →₀ ℕ, Primitive a ∧ Primitive a' ∧ (∃ d ≠ 0, d • a ∈ Q.support) ∧
      (∃ d ≠ 0, d • a' ∈ Q.support) ∧
      (∃ D : ℕ, 0 < D ∧ ∀ e ∈ Q.support, ∃ r k : ℕ, D • e = r • a + k • a') ∧
      let b := index S a
      let b' := index S a'
      2 ≤ b ∧ 2 ≤ b' ∧ b ≠ b' ∧
      (∃ C : ℕ, ∀ s ∈ listSupport A, ∃ w r k : ℕ, 1 ≤ w ∧ w ≤ C ∧ s = w * b ^ r * b' ^ k) ∧
      limitingSupport A ⊆ segment ℝ (Fam.xvec S b) (Fam.xvec S b') ∧
      ∀ ℓ : ℕ, ℓ.Prime →
        (ℓ ∣ b → trace A ℓ ⊆ {Fam.xvec S b'}) ∧ (ℓ ∣ b' → trace A ℓ ⊆ {Fam.xvec S b}) ∧
        (ℓ ∣ b → ℓ ∣ b' → trace A ℓ = ∅)) := by
  rcases support_form hs A Q one num hd with ⟨h1, C, hC⟩ | ⟨a, prim, mul, -, C, hC⟩ |
    ⟨a, a', prim, prim', ne, mul, mul', comb, C, hC⟩
  · exact Or.inl ⟨h1, ⟨C, hC⟩, limiting_bounded A hC⟩
  · have hb := Cons.two_le_index hs prim.ne_zero
    exact Or.inr (Or.inl ⟨a, prim, mul, hb, ⟨C, hC⟩, limiting_one hs A hb hC,
      fun ℓ pr hℓ => trace_one hs A hb hC pr hℓ⟩)
  · have hb := Cons.two_le_index hs prim.ne_zero
    have hb' := Cons.two_le_index hs prim'.ne_zero
    have hC' : ∀ s ∈ listSupport A, ∃ w r k : ℕ, 1 ≤ w ∧ w ≤ C ∧
        s = w * index S a' ^ r * index S a ^ k := fun s h => by
      obtain ⟨w, r, k, h1, h2, e⟩ := hC s h
      exact ⟨w, k, r, h1, h2, by rw [e]; ring⟩
    exact Or.inr (Or.inr ⟨a, a', prim, prim', mul, mul', comb, hb, hb',
      fun e => ne (indexInj hs e), ⟨C, hC⟩, limiting_two hs A hb hb' hC, fun ℓ pr =>
      ⟨fun hℓ => (trace_two hs A hb hb' hC pr hℓ).1, fun hℓ => (trace_two hs A hb' hb hC' pr hℓ).1,
        fun h h' => (trace_two hs A hb hb' hC pr h).2 h'⟩⟩)

/-- **Remark 9.4 (2) for the denominator `Δ` of Corollary 8.3**: `den i j` are the reduced
denominators of the entries and `Δ`, `Δ(0) = 1`, is their least common multiple. The conclusion is
the one of `scope_two`; here only the inclusions for the traces are repeated. -/
theorem common_of_lcm {L : Labels} {I : Type} (A : I → L → RowRing S)
    (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (Δ : MvPolynomial S K) (lcm : ∀ C : MvPolynomial S K, (∀ i j, den i j ∣ C) ↔ Δ ∣ C) :
    ∀ i j, ∃ N : MvPolynomial S K, (Δ : RowRing S) * A i j = N := by
  intro i j
  obtain ⟨c, hc⟩ := (lcm Δ).mpr dvd_rfl i j
  refine ⟨c * num i j, ?_⟩
  rw [hc, MvPolynomial.coe_mul, MvPolynomial.coe_mul, ← eq i j]
  ring

/-! ### The hypothesis of Theorem A(1) -/

variable {I : Type} [Fintype I]

/-- The hypothesis of Theorem A(1) gives symbols with a common denominator in two directions
(Proposition `diffspan`). The construction is the one of `Scope3.exists_trace_point_of_A1`. -/
theorem symbols_of_A1 (hs : PrimeSet S) (P : I → MvPolynomial S K)
    (hP : ∀ i, P i ≠ 0) {f : I → Series} (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (CandidateI.Width.diffSpace P) ≤ 2) :
    ∃ (T : Alphabet) (hT : PrimeSet T) (L : Labels) (B : I → L → RowRing T) (Q : MvPolynomial T K),
      S ⊆ T ∧ (∀ i j, RegularOperator T (B i j)) ∧ (∀ i, f i = action hT (B i)) ∧
      constantCoeff Q = 1 ∧ (∀ i j, ∃ N : MvPolynomial T K, (Q : RowRing T) * B i j = N) ∧
      Module.finrank ℚ (Submodule.span ℚ
        (Width.vec '' (Q.support : Set (T →₀ ℕ)))) ≤ 2 := by
  choose pre hpre using fun i => CandidateI.A1.prefixOf hs (hP i) (hz i) (hr i)
  obtain ⟨T, sub, hT, a, -, ha⟩ := CandidateI.A1.effectiveDataOf hs pre hz
  let L : Labels := univ.biUnion fun i => (a i).L
  let B : I → L → RowRing T := fun i j =>
    if h : j.val ∈ (a i).L then (a i).U ⟨j.val, h⟩ else 0
  let N' : I → L → MvPolynomial T K := fun i j =>
    if h : j.val ∈ (a i).L then (a i).N ⟨j.val, h⟩ else 0
  have rowB : ∀ i j, ((a i).Q : RowRing T) * B i j = N' i j := by
    intro i j
    by_cases h : j.val ∈ (a i).L
    · simp only [B, N', h, ↓reduceDIte]
      exact (a i).row _
    · simp only [B, N', h, ↓reduceDIte, mul_zero, MvPolynomial.coe_zero]
  have hQ0 : ∀ i, (a i).Q ≠ 0 := fun i h => (a i).unit (by rw [h, map_zero])
  have hid : ∀ i, f i = action hT (B i) := by
    intro i
    refine ArticleI.uniqueness hT (hQ0 i) (by rw [hz i, action_zero]) ?_
    rw [(a i).eq, action_clear hT (B i) (a i).Q (N' i) (rowB i)]
    unfold expression
    let G : Option Label → Series := fun x =>
      if h : x ∈ (a i).L then applyOp T ((a i).N ⟨x, h⟩) (basisSeed x) else 0
    have h1 : ∑ j : (a i).L, applyOp T ((a i).N j) (basisSeed j.val) = ∑ x ∈ (a i).L, G x := by
      rw [← Finset.sum_coe_sort (a i).L G]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [G, j.2]
    have h2 : ∑ j : L, applyOp T (N' i j) (basisSeed j.val) = ∑ x ∈ L, G x := by
      rw [← Finset.sum_coe_sort L G]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : j.val ∈ (a i).L
      · simp [G, N', h]
      · simp [G, N', h, opZero]
    rw [h1, h2]
    refine Finset.sum_subset (fun x hx => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩) ?_
    intro x _ hx
    simp [G, hx]
  set c : K := MvPolynomial.constantCoeff (∏ i, (a i).Q) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (a i).unit
  set Q : MvPolynomial T K := MvPolynomial.C c⁻¹ * ∏ i, (a i).Q with hQdef
  have one : MvPolynomial.constantCoeff Q = 1 := by
    rw [hQdef, map_mul, MvPolynomial.constantCoeff_C, ← hc, inv_mul_cancel₀ hc0]
  have num : ∀ i j, ∃ N : MvPolynomial T K, (Q : RowRing T) * B i j = N := by
    intro i j
    refine ⟨MvPolynomial.C c⁻¹ * (∏ k ∈ univ.erase i, (a k).Q) * N' i j, ?_⟩
    rw [hQdef, ← Finset.mul_prod_erase univ (fun k => (a k).Q) (mem_univ i)]
    simp only [MvPolynomial.coe_mul]
    rw [← rowB i j]
    ring
  have reg : ∀ i j, RegularOperator T (B i j) := fun i j => by
    obtain ⟨N, hN⟩ := num i j
    exact ⟨N, Q, one, hN⟩
  have hdvdQ : Q ∣ ∏ i, widen sub (P i) := by
    have h1 : (∏ i, (a i).Q) ∣ ∏ i, widen sub (P i) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun i _ => by rw [ha i]; exact map_dvd (widen sub) (hpre i)
    rw [hQdef]
    exact (IsUnit.mul_left_dvd (IsUnit.map MvPolynomial.C
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hc0)))).mpr h1
  have hdim := CandidateI.A1.dim_le_of_dvd P hP sub (fun _ : Unit => Q) (fun _ => hdvdQ)
    (fun _ => by rw [one]; exact one_ne_zero)
  have hU : (univ.biUnion fun _ : Unit => Q.support) = Q.support := by simp
  rw [hU] at hdim
  exact ⟨T, hT, L, B, Q, sub, reg, hid, one, num, le_trans hdim hd⟩

/-- Two choices of symbols of the same functions have the same support in `ℕ`. -/
theorem listSupport_eq_of_action_eq {S T : Alphabet} (hS : PrimeSet S) (hT : PrimeSet T)
    {L L' : Labels} {I : Type} (B : I → L → RowRing S) (B' : I → L' → RowRing T)
    (reg : ∀ i j, RegularOperator S (B i j)) (reg' : ∀ i j, RegularOperator T (B' i j))
    (eq : ∀ i, action hS (B i) = action hT (B' i)) : listSupport B = listSupport B' := by
  have hU : PrimeSet (S ∪ T) := fun q hq => (mem_union.mp hq).elim (hS q) (hT q)
  have iS : S ⊆ S ∪ T := subset_union_left
  have iT : T ⊆ S ∪ T := subset_union_right
  have lS : L ⊆ L ∪ L' := subset_union_left
  have lT : L' ⊆ L ∪ L' := subset_union_right
  have hC : (fun i => zeroExt (L ∪ L') (widenList iS B i)) =
      (fun i => zeroExt (L ∪ L') (widenList iT B' i)) := by
    funext i
    have h1 : action hU (zeroExt (L ∪ L') (widenList iS B i)) =
        action hU (zeroExt (L ∪ L') (widenList iT B' i)) := by
      rw [zeroExt_action hU lS, zeroExt_action hU lT, widen_action iS hS hU reg i,
        widen_action iT hT hU reg' i]
      exact eq i
    exact I4Base.PrimitiveSeeds.action_injective hU h1
  rw [← widen_support iS B, ← widen_support iT B', ← Choice.listSupport_zeroExt lS (widenList iS B),
    ← Choice.listSupport_zeroExt lT (widenList iT B')]
  exact congrArg listSupport hC

/-- `B` is a choice of regular symbols, over the prime alphabet `T` and the labels `L`, of the
functions `f_i`. -/
def Symbols (f : I → Series) (T : Alphabet) (L : Labels) (B : I → L → RowRing T) : Prop :=
  (∀ i j, RegularOperator T (B i j)) ∧ ∃ hT : PrimeSet T, ∀ i, f i = action hT (B i)

/-- **Remark 9.4 (2) and Theorem A(1)**: let `P_i(V) f_i = R_i` with allowed `R_i`, `P_i ≠ 0` and
`dim_ℚ ∑ L(P_i) ≤ 2`. One of the following holds, with the same bases for every choice `B` of
symbols of the `f_i` (any prime alphabet, any labels).
* `Λ` is empty.
* There is `b ≥ 2` with `Λ ⊆ {x(b)}` and empty trace at every prime dividing `b`.
* There are `b, b' ≥ 2` such that `Λ` lies in the segment from `x(b)` to `x(b')`, the trace at a
  prime `ℓ ∣ b` lies in `{x(b')}`, the trace at a prime `ℓ ∣ b'` in `{x(b)}`, and the trace is empty
  if `ℓ` divides both.
Uses: none.
Difference: one alphabet for all equations. -/
theorem scope_A1 (hs : PrimeSet S) (P : I → MvPolynomial S K)
    (hP : ∀ i, P i ≠ 0) {f : I → Series} (hz : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (hr : ∀ i, AllowedRHS (applyOp S (P i) (f i)))
    (hd : Module.finrank ℚ (CandidateI.Width.diffSpace P) ≤ 2) :
    (∀ T L B, Symbols f T L B → limitingSupport B = ∅) ∨
    (∃ b : ℕ, 2 ≤ b ∧ ∀ T L B, Symbols f T L B → limitingSupport B ⊆ {Fam.xvec T b} ∧
      ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ b → trace B ℓ = ∅) ∨
    (∃ b b' : ℕ, 2 ≤ b ∧ 2 ≤ b' ∧ ∀ T L B, Symbols f T L B →
      limitingSupport B ⊆ segment ℝ (Fam.xvec T b) (Fam.xvec T b') ∧
      ∀ ℓ : ℕ, ℓ.Prime →
        (ℓ ∣ b → trace B ℓ ⊆ {Fam.xvec T b'}) ∧ (ℓ ∣ b' → trace B ℓ ⊆ {Fam.xvec T b}) ∧
        (ℓ ∣ b → ℓ ∣ b' → trace B ℓ = ∅)) := by
  obtain ⟨T₀, hT₀, L₀, B₀, Q, -, reg₀, eq₀, one, num, hd₀⟩ := symbols_of_A1 hs P hP hz hr hd
  have same : ∀ T L B, Symbols f T L B → PrimeSet T ∧ listSupport B = listSupport B₀ := by
    rintro T L B ⟨reg, hT, eq⟩
    exact ⟨hT, listSupport_eq_of_action_eq hT hT₀ B B₀ reg reg₀ fun i => (eq i).symm.trans (eq₀ i)⟩
  rcases support_form hT₀ B₀ Q one num hd₀ with ⟨-, C, hC⟩ | ⟨a, prim, -, -, C, hC⟩ |
    ⟨a, a', prim, prim', -, -, -, -, C, hC⟩
  · refine Or.inl fun T L B h => limiting_bounded B (C := C) ?_
    rw [(same T L B h).2]
    exact hC
  · have hb := Cons.two_le_index hT₀ prim.ne_zero
    refine Or.inr (Or.inl ⟨_, hb, fun T L B h => ?_⟩)
    obtain ⟨hT, e⟩ := same T L B h
    rw [← e] at hC
    exact ⟨limiting_one hT B hb hC, fun ℓ pr hℓ => trace_one hT B hb hC pr hℓ⟩
  · have hb := Cons.two_le_index hT₀ prim.ne_zero
    have hb' := Cons.two_le_index hT₀ prim'.ne_zero
    refine Or.inr (Or.inr ⟨_, _, hb, hb', fun T L B h => ?_⟩)
    obtain ⟨hT, e⟩ := same T L B h
    rw [← e] at hC
    have hC' : ∀ s ∈ listSupport B, ∃ w r k : ℕ, 1 ≤ w ∧ w ≤ C ∧
        s = w * index T₀ a' ^ r * index T₀ a ^ k := fun s h => by
      obtain ⟨w, r, k, h1, h2, e⟩ := hC s h
      exact ⟨w, k, r, h1, h2, by rw [e]; ring⟩
    exact ⟨limiting_two hT B hb hb' hC, fun ℓ pr => ⟨fun hℓ => (trace_two hT B hb hb' hC pr hℓ).1,
      fun hℓ => (trace_two hT B hb' hb hC' pr hℓ).1, fun h h' => (trace_two hT B hb hb' hC pr h).2 h'⟩⟩

end
end CandidateI.Trace.TwoDirections
