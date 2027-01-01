import CandidateI.Trace.Entries
import CandidateI.Thin.ConsExample

/-!
# Remark 9.4 (`thinscope`) (4): Theorem 9.2 does not contain Theorem 6.3

Article I, `thin.tex`, Remark `thinscope` (4). For a finite set `S` of primes let
`B = ∑_{i ≠ j} 1/((1 − X_i)(1 − X_i^5 X_j))`, the sum over ordered pairs of distinct elements of `S`
(`crossSymbol`), at the seed `Θ_{0,1}`. Then:
* the support is the union of the sets `{i^a j^b : a ≥ 5b ≥ 0}` (`cross_support`);
* `Λ` is the union of the segments from `e_i` to `P_{ij}` (`cross_limiting`);
* for `S = {2, 3, 5}` no trace is finite (`cross_trace`), and the regions `{x_i ≥ λ_i}`,
  `λ_i = min_{j ≠ i} 5 log i/(5 log i + log j)`, cover `Λ` with total cost `∑ (1 − λ_i) < 0.67`
  (`cross_cover`), so Theorem 6.3 applies.
Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset
open CandidateI.Thin CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Trace.Cover
noncomputable section

open CandidateI.Trace.Cones CandidateI.Trace.Entries

variable {S : Alphabet}

/-- The list with one symbol, whose single entry `B` is at the seed `Θ_{0,1} = z/(1 − z)`. -/
abbrev single (B : RowRing S) : Unit → (({some Cons.labelOne} : Labels) : Type) → RowRing S :=
  column (some Cons.labelOne) fun _ => B

theorem listSupport_single (B : RowRing S) :
    listSupport (single B) = {s | ∃ a, MvPowerSeries.coeff a B ≠ 0 ∧ s = index S a} := by
  rw [single, listSupport_column]
  simp

/-- The symbol `∑_{i ≠ j} 1/((1 − X_i)(1 − X_i^5 X_j))`, expanded at the origin. -/
def crossSymbol (S : Alphabet) : RowRing S :=
  ∑ ij ∈ (univ : Finset S).offDiag,
    ((1 - MvPowerSeries.X ij.1) * (1 - MvPowerSeries.X ij.1 ^ 5 * MvPowerSeries.X ij.2))⁻¹

/-- `P_{ij} = (5 log i · e_i + log j · e_j)/(5 log i + log j)`. -/
def cornerP (i j : S) : S → ℝ :=
  (5 * Real.log (i : ℕ) + Real.log (j : ℕ))⁻¹ •
    ((5 * Real.log (i : ℕ)) • Pi.single i (1 : ℝ) + Real.log (j : ℕ) • Pi.single j (1 : ℝ))

/-- `P_{ij} = x(i^5 j)`. -/
theorem xvec_corner (hs : PrimeSet S) (i j : S) :
    Fam.xvec S ((i : ℕ) ^ 5 * j) = cornerP i j := by
  have hi := (hs i i.2)
  have hj := (hs j j.2)
  have hlog : Real.log (((i : ℕ) ^ 5 * j : ℕ) : ℝ) = 5 * Real.log (i : ℕ) + Real.log (j : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_ne_zero _ (by exact_mod_cast hi.ne_zero))
      (by exact_mod_cast hj.ne_zero), Real.log_pow]
    norm_num
  funext ℓ
  have hfac : (((i : ℕ) ^ 5 * j).factorization (ℓ : ℕ) : ℝ) =
      5 * (if ℓ = i then 1 else 0) + (if ℓ = j then 1 else 0) := by
    have s : ∀ (m : S) (c : ℕ), (Finsupp.single (m : ℕ) c : ℕ →₀ ℕ) (ℓ : ℕ) =
        if ℓ = m then c else 0 := fun m c => by
      rw [Finsupp.single_apply]
      exact if_congr ⟨fun h => Subtype.ext h.symm, fun h => (congrArg Subtype.val h).symm⟩ rfl rfl
    rw [Nat.factorization_mul (pow_ne_zero _ hi.ne_zero) hj.ne_zero, hi.factorization_pow,
      hj.factorization, Finsupp.add_apply, s, s]
    split_ifs <;> norm_num
  unfold Fam.xvec cornerP
  rw [hlog, hfac]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
  by_cases h1 : ℓ = i
  · by_cases h2 : ℓ = j
    · have h3 : i = j := h1.symm.trans h2
      subst h3
      subst h1
      simp only [↓reduceIte]
      ring
    · subst h1
      simp only [↓reduceIte, h2]
      ring
  · by_cases h2 : ℓ = j
    · subst h2
      simp only [↓reduceIte, h1]
      ring
    · simp only [↓reduceIte, h1, h2]
      ring

theorem monomial_ne (i j : S) :
    (Finsupp.single i 5 + Finsupp.single j 1 : S →₀ ℕ) ≠ 0 := fun h => by
  have := DFunLike.congr_fun h i
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at this
  omega

theorem single_ne (i : S) : (Finsupp.single i 1 : S →₀ ℕ) ≠ 0 := by simp

/-- A term of the symbol as a product of two geometric series. -/
theorem term_eq (i j : S) :
    ((1 - MvPowerSeries.X i) * (1 - MvPowerSeries.X i ^ 5 * MvPowerSeries.X j) : RowRing S)⁻¹ =
      geo (fun _ : Fin 1 => Finsupp.single i 5 + Finsupp.single j 1) *
        geo (fun _ : Fin 1 => Finsupp.single i 1) := by
  rw [MvPowerSeries.mul_inv_rev]
  have h1 : (MvPowerSeries.X i ^ 5 * MvPowerSeries.X j : RowRing S) =
      MvPowerSeries.monomial (Finsupp.single i 5 + Finsupp.single j 1) (1 : K) := by
    rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [h1]
  unfold geo
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rfl

theorem term_nat (i j : S) : NatCoeffs
    ((1 - MvPowerSeries.X i) * (1 - MvPowerSeries.X i ^ 5 * MvPowerSeries.X j) : RowRing S)⁻¹ := by
  rw [term_eq]
  exact (geo_nat fun _ => monomial_ne i j).mul (geo_nat fun _ => single_ne i)

theorem term_support (hs : PrimeSet S) (i j : S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a
      ((1 - MvPowerSeries.X i) * (1 - MvPowerSeries.X i ^ 5 * MvPowerSeries.X j) : RowRing S)⁻¹ ≠ 0 ↔
      ∃ r k : ℕ, a = k • (Finsupp.single i 5 + Finsupp.single j 1) + r • Finsupp.single i 1 := by
  rw [term_eq, coeff_mul_ne (geo_nat fun _ => monomial_ne i j) (geo_nat fun _ => single_ne i)]
  constructor
  · rintro ⟨x, y, rfl, hx, hy⟩
    obtain ⟨n, rfl⟩ := (geo_support hs (fun _ => monomial_ne i j) x).mp hx
    obtain ⟨m, rfl⟩ := (geo_support hs (fun _ => single_ne i) y).mp hy
    exact ⟨m 0, n 0, by simp⟩
  · rintro ⟨r, k, rfl⟩
    exact ⟨_, _, rfl, (geo_support hs (fun _ => monomial_ne i j) _).mpr ⟨fun _ => k, by simp⟩,
      (geo_support hs (fun _ => single_ne i) _).mpr ⟨fun _ => r, by simp⟩⟩

/-- The dilations of the summand `(i, j)`. -/
theorem index_term (i j : S) (r k : ℕ) :
    index S (k • (Finsupp.single i 5 + Finsupp.single j 1) + r • Finsupp.single i 1) =
      (i : ℕ) ^ r * ((i : ℕ) ^ 5 * j) ^ k := by
  rw [indexAdd, Cons.index_smul, Cons.index_smul, indexAdd, index_single, index_single,
    index_single, pow_one, pow_one, mul_comm]

/-- The support of the list, first form: products of powers of `i` and `i^5 j`. -/
theorem cross_support' (hs : PrimeSet S) :
    listSupport (single (crossSymbol S)) = ⋃ ij ∈ (univ : Finset S).offDiag,
      {s | ∃ r k : ℕ, s = (ij.1 : ℕ) ^ r * ((ij.1 : ℕ) ^ 5 * ij.2) ^ k} := by
  rw [listSupport_single]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨a, h, rfl⟩
    obtain ⟨ij, hij, h⟩ := (coeff_sum_ne _ (fun ij : S × S => term_nat ij.1 ij.2) a).mp h
    obtain ⟨r, k, rfl⟩ := (term_support hs ij.1 ij.2 a).mp h
    exact ⟨ij, hij, r, k, index_term _ _ _ _⟩
  · rintro ⟨ij, hij, r, k, rfl⟩
    exact ⟨_, (coeff_sum_ne _ (fun ij : S × S => term_nat ij.1 ij.2) _).mpr
      ⟨ij, hij, (term_support hs ij.1 ij.2 _).mpr ⟨r, k, rfl⟩⟩, (index_term _ _ _ _).symm⟩

/-- **The support** is the union of the sets `{i^a j^b : a ≥ 5b ≥ 0}` over the ordered pairs of
distinct elements of `S`. -/
theorem cross_support (hs : PrimeSet S) :
    listSupport (single (crossSymbol S)) =
      {s | ∃ i j : S, i ≠ j ∧ ∃ a b : ℕ, 5 * b ≤ a ∧ s = (i : ℕ) ^ a * (j : ℕ) ^ b} := by
  rw [cross_support' hs]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_offDiag, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ij, hij, r, k, rfl⟩
    exact ⟨ij.1, ij.2, hij, r + 5 * k, k, by omega, by ring⟩
  · rintro ⟨i, j, hij, a, b, hab, rfl⟩
    refine ⟨(i, j), hij, a - 5 * b, b, ?_⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [Nat.add_sub_cancel_left]
    ring

/-- The symbol is a regular operator fraction. -/
theorem cross_regular (S : Alphabet) : RegularOperator S (crossSymbol S) :=
  regular_sum _ fun ij _ => by
    rw [term_eq]
    exact regular_mul (geo_regular fun _ => monomial_ne ij.1 ij.2)
      (geo_regular fun _ => single_ne ij.1)

/-- **`Λ` is the union of the segments from `e_i` to `P_{ij}`.** -/
theorem cross_limiting (hs : PrimeSet S) :
    limitingSupport (single (crossSymbol S)) =
      ⋃ ij ∈ (univ : Finset S).offDiag, segment ℝ (Pi.single ij.1 1) (cornerP ij.1 ij.2) := by
  rw [limitingSupport_eq, cross_support' hs, limSupport_biUnion]
  refine Set.iUnion₂_congr fun ij _ => ?_
  have h1 := (hs ij.1 ij.1.2).two_le
  have h2 : 2 ≤ (ij.1 : ℕ) ^ 5 * ij.2 :=
    h1.trans ((Nat.le_self_pow (by norm_num) _).trans
      (Nat.le_mul_of_pos_right _ (hs ij.2 ij.2.2).pos))
  rw [limSupport_two hs h1 h2, xvec_prime hs, xvec_corner hs]

/-! ### The traces -/

theorem corner_apply_ne (i j ℓ : S) (hi : ℓ ≠ i) (hj : ℓ ≠ j) : cornerP i j ℓ = 0 := by
  simp [cornerP, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj]

/-- A segment not meeting the coordinate `p` lies in the trace at `p`. -/
theorem segment_sub_trace (hs : PrimeSet S) {p : ℕ} {i j : S} (hij : i ≠ j) (hi : (i : ℕ) ≠ p)
    (hj : (j : ℕ) ≠ p) :
    segment ℝ (Pi.single i (1 : ℝ)) (cornerP i j) ⊆ trace (single (crossSymbol S)) p := by
  intro x hx
  refine ⟨?_, fun hp => ?_⟩
  · rw [cross_limiting hs]
    exact Set.mem_iUnion₂.mpr ⟨(i, j), by simpa [Finset.mem_offDiag] using hij, hx⟩
  · obtain ⟨u, w, -, -, -, rfl⟩ := hx
    have h1 : (⟨p, hp⟩ : S) ≠ i := fun e => hi (congrArg Subtype.val e).symm
    have h2 : (⟨p, hp⟩ : S) ≠ j := fun e => hj (congrArg Subtype.val e).symm
    simp [corner_apply_ne i j _ h1 h2, Pi.single_eq_of_ne h1]

/-- The segment from `e_i` to `P_{ij}` is infinite. -/
theorem segment_infinite (hs : PrimeSet S) {i j : S} (hij : i ≠ j) :
    (segment ℝ (Pi.single i (1 : ℝ)) (cornerP i j)).Infinite := by
  refine (convex_segment _ _).isPreconnected.infinite_of_nontrivial
    ⟨_, left_mem_segment ℝ _ _, _, right_mem_segment ℝ _ _, fun h => ?_⟩
  have h1 := congrFun h j
  have li := Fam.prime_pos hs i
  have lj := Fam.prime_pos hs j
  have h2 : cornerP i j j = (5 * Real.log (i : ℕ) + Real.log (j : ℕ))⁻¹ * Real.log (j : ℕ) := by
    simp [cornerP, Pi.single_eq_of_ne hij.symm]
  rw [Pi.single_eq_of_ne hij.symm, h2] at h1
  have : 0 < (5 * Real.log (i : ℕ) + Real.log (j : ℕ))⁻¹ * Real.log (j : ℕ) := by positivity
  linarith

/-! ### The alphabet `{2, 3, 5}` -/

/-- The alphabet `{2, 3, 5}`. -/
abbrev three : Alphabet := {2, 3, 5}

theorem three_prime : PrimeSet three := by
  intro p hp
  simp only [three, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

abbrev p2 : three := ⟨2, by simp⟩
abbrev p3 : three := ⟨3, by simp⟩
abbrev p5 : three := ⟨5, by simp⟩

theorem three_cases (i : three) : i = p2 ∨ i = p3 ∨ i = p5 := by
  obtain ⟨p, hp⟩ := i
  simp only [three, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem three_univ : (univ : Finset three) = {p2, p3, p5} := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact three_cases i

theorem sum_three {M : Type} [AddCommMonoid M] (f : three → M) :
    ∑ i, f i = f p2 + (f p3 + f p5) := by
  rw [three_univ, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]

/-- **Remark 9.4 (4), the traces** for `S = {2, 3, 5}`. The trace at `2` contains the segments from
`e_3` to `P_{35}` and from `e_5` to `P_{53}`, and similarly at `3` and `5`; at any other prime the
trace is `Λ`. No trace is finite. -/
theorem cross_trace :
    let A := single (crossSymbol three)
    (segment ℝ (Pi.single p3 1) (cornerP p3 p5) ∪ segment ℝ (Pi.single p5 1) (cornerP p5 p3) ⊆
      trace A 2) ∧
    (segment ℝ (Pi.single p2 1) (cornerP p2 p5) ∪ segment ℝ (Pi.single p5 1) (cornerP p5 p2) ⊆
      trace A 3) ∧
    (segment ℝ (Pi.single p2 1) (cornerP p2 p3) ∪ segment ℝ (Pi.single p3 1) (cornerP p3 p2) ⊆
      trace A 5) ∧
    (∀ p : ℕ, p ∉ three → trace A p = limitingSupport A) ∧
    ∀ p : ℕ, ¬ (trace A p).Finite := by
  intro A
  have h23 : p2 ≠ p3 := by simp
  have h25 : p2 ≠ p5 := by simp
  have h35 : p3 ≠ p5 := by simp
  refine ⟨Set.union_subset (segment_sub_trace three_prime h35 (by simp) (by simp))
      (segment_sub_trace three_prime h35.symm (by simp) (by simp)),
    Set.union_subset (segment_sub_trace three_prime h25 (by simp) (by simp))
      (segment_sub_trace three_prime h25.symm (by simp) (by simp)),
    Set.union_subset (segment_sub_trace three_prime h23 (by simp) (by simp))
      (segment_sub_trace three_prime h23.symm (by simp) (by simp)), fun p hp => ?_, fun p => ?_⟩
  · exact Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, fun h => absurd h hp⟩
  · by_cases h2 : p = 2
    · subst h2
      exact fun h => segment_infinite three_prime h35
        (h.subset (segment_sub_trace three_prime h35 (by simp) (by simp)))
    · by_cases h3 : p = 3
      · subst h3
        exact fun h => segment_infinite three_prime h25
          (h.subset (segment_sub_trace three_prime h25 (by simp) (by simp)))
      · exact fun h => segment_infinite three_prime h23
          (h.subset (segment_sub_trace three_prime h23 (Ne.symm h2) (Ne.symm h3)))

/-! ### The strict cover -/

/-- `λ_i = min_{j ≠ i} 5 log i/(5 log i + log j)`. -/
def lam (i : S) : ℝ :=
  ⨅ j : {j : S // j ≠ i}, 5 * Real.log (i : ℕ) / (5 * Real.log (i : ℕ) + Real.log (j.val : ℕ))

theorem lam_le {i j : S} (h : j ≠ i) :
    lam i ≤ 5 * Real.log (i : ℕ) / (5 * Real.log (i : ℕ) + Real.log (j : ℕ)) :=
  ciInf_le (Set.finite_range _).bddBelow (⟨j, h⟩ : {j : S // j ≠ i})

/-- On the segment from `e_i` to `P_{ij}` the coordinate `x_i` is at least `λ_i`. -/
theorem lam_le_segment (hs : PrimeSet S) {i j : S} (h : j ≠ i) {x : S → ℝ}
    (hx : x ∈ segment ℝ (Pi.single i (1 : ℝ)) (cornerP i j)) : lam i ≤ x i := by
  have li := Fam.prime_pos hs i
  have lj := Fam.prime_pos hs j
  obtain ⟨u, w, hu, hw, huw, rfl⟩ := hx
  have h2 : cornerP i j i = 5 * Real.log (i : ℕ) / (5 * Real.log (i : ℕ) + Real.log (j : ℕ)) := by
    simp only [cornerP, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne h.symm]
    ring
  have h3 : 5 * Real.log (i : ℕ) / (5 * Real.log (i : ℕ) + Real.log (j : ℕ)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, h2]
  have h4 := lam_le h
  set q := 5 * Real.log (i : ℕ) / (5 * Real.log (i : ℕ) + Real.log (j : ℕ))
  calc lam i ≤ q := h4
    _ = u * q + w * q := by rw [← add_mul, huw, one_mul]
    _ ≤ u * 1 + w * q := by nlinarith

/-- A lower bound for `λ_i` from inequalities between powers. -/
theorem le_lam (hs : PrimeSet S) {i : S} (hne : ∃ j : S, j ≠ i) {m n : ℕ} (hn : 0 < n)
    (h : ∀ j : S, j ≠ i → (j : ℕ) ^ n ≤ (i : ℕ) ^ m) :
    5 * (n : ℝ) / (5 * n + m) ≤ lam i := by
  obtain ⟨j₀, hj₀⟩ := hne
  have : Nonempty {j : S // j ≠ i} := ⟨⟨j₀, hj₀⟩⟩
  refine le_ciInf fun ⟨j, hj⟩ => ?_
  have li := Fam.prime_pos hs i
  have lj := Fam.prime_pos hs j
  have h1 : (n : ℝ) * Real.log (j : ℕ) ≤ m * Real.log (i : ℕ) := by
    rw [← Real.log_pow, ← Real.log_pow]
    refine Real.log_le_log (pow_pos (by exact_mod_cast (hs j j.2).pos) _) ?_
    exact_mod_cast h j hj
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Remark 9.4 (4), the strict cover** for `S = {2, 3, 5}`: the regions `{x_i ≥ λ_i}` cover `Λ`,
`∑ (1 − λ_i) < 0.67`. The last three clauses are the hypotheses of Theorem 6.3 (`paircones`) for the
anchors `b_i = λ_i e_i`, in the form of `CandidateI.Principal.theorem_6_3`. -/
theorem cross_cover :
    let A := single (crossSymbol three)
    let b : three → three → ℝ := fun i => Pi.single i (lam i)
    ∑ i : three, (1 - lam i) < 0.67 ∧
    (∀ x ∈ limitingSupport A, ∃ i : three, lam i ≤ x i) ∧
    ((∀ i p, 0 ≤ b i p) ∧ ∀ i, ∑ p, b i p ≤ 1) ∧
    (∑ i, (1 - ∑ p, b i p) < 1) ∧
    ∀ x ∈ limitingSupport A, ∃ i, ∀ p, b i p ≤ x p := by
  intro A b
  have hs := three_prime
  have l2 : 5 * ((3 : ℕ) : ℝ) / (5 * (3 : ℕ) + (7 : ℕ)) ≤ lam p2 :=
    le_lam hs ⟨p3, by simp⟩ (by norm_num) fun j hj => by
      rcases three_cases j with rfl | rfl | rfl
      · exact absurd rfl hj
      · norm_num
      · norm_num
  have l3 : 5 * ((15 : ℕ) : ℝ) / (5 * (15 : ℕ) + (22 : ℕ)) ≤ lam p3 :=
    le_lam hs ⟨p2, by simp⟩ (by norm_num) fun j hj => by
      rcases three_cases j with rfl | rfl | rfl
      · norm_num
      · exact absurd rfl hj
      · norm_num
  have l5 : 5 * ((10 : ℕ) : ℝ) / (5 * (10 : ℕ) + (7 : ℕ)) ≤ lam p5 :=
    le_lam hs ⟨p2, by simp⟩ (by norm_num) fun j hj => by
      rcases three_cases j with rfl | rfl | rfl
      · norm_num
      · norm_num
      · exact absurd rfl hj
  norm_num at l2 l3 l5
  have cost : ∑ i : three, (1 - lam i) < 0.67 := by
    rw [sum_three]
    norm_num
    linarith
  have cover : ∀ x ∈ limitingSupport A, ∃ i : three, lam i ≤ x i := by
    intro x hx
    rw [cross_limiting hs] at hx
    obtain ⟨ij, hij, hx⟩ := Set.mem_iUnion₂.mp hx
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hij
    exact ⟨ij.1, lam_le_segment hs hij.symm hx⟩
  have lam0 : ∀ i : three, 0 ≤ lam i := by
    intro i
    rcases three_cases i with rfl | rfl | rfl <;> linarith
  have lam1 : ∀ i : three, lam i ≤ 1 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : three, j ≠ i := by
      rcases three_cases i with rfl | rfl | rfl
      · exact ⟨p3, by simp⟩
      · exact ⟨p2, by simp⟩
      · exact ⟨p2, by simp⟩
    have li := Fam.prime_pos hs i
    have lj := Fam.prime_pos hs j
    exact (lam_le hj).trans ((div_le_one (by positivity)).mpr (by linarith))
  have sumb : ∀ i, ∑ p, b i p = lam i := fun i =>
    (Finset.sum_eq_single i (fun p _ h => Pi.single_eq_of_ne h _)
      fun h => absurd (Finset.mem_univ i) h).trans (Pi.single_eq_same _ _)
  have simplexPos : ∀ x ∈ limitingSupport A, ∀ p, 0 ≤ x p := fun x hx => by
    rw [limitingSupport_eq] at hx
    exact (Fam.limSupport_sub three hs (listSupport_smooth hs A) hx).1
  refine ⟨cost, cover, ⟨fun i p => ?_, fun i => (sumb i).trans_le (lam1 i)⟩, ?_, fun x hx => ?_⟩
  · by_cases h : p = i
    · subst h
      simpa [b] using lam0 p
    · simp [b, Pi.single_eq_of_ne h]
  · rw [Finset.sum_congr rfl fun i _ => by rw [sumb i]]
    exact cost.trans (by norm_num)
  · obtain ⟨i, hi⟩ := cover x hx
    refine ⟨i, fun p => ?_⟩
    by_cases h : p = i
    · subst h
      simpa [b] using hi
    · simpa [b, Pi.single_eq_of_ne h] using simplexPos x hx p

end
end CandidateI.Trace.Cover
