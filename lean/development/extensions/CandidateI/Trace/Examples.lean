import CandidateI.Trace.Cover
import CandidateI.PrincipalFamily

/-!
# Remark 9.4 (`thinscope`) (5), (6), and two examples in two directions

Article I, `thin.tex`.
* `pair_traces`: Remark `thinscope` (5), the solutions `F_{23}`, `F_{57}` of `f − V_2 f − V_3 f = z/(1−z)`
  and `f − V_5 f − V_7 f = z/(1−z)`: their traces, the limiting support of the pair, and the fact that
  no prime gives the pair a finite trace.
* `simplex_traces`: Remark `thinscope` (6), the solutions of `(1 − V_2 − V_3 − V_5) f = Θ`.
* `weight_symbol`: Remark `thinscope` (6), the symbol of the weight `ν_2 ν_3 ν_5`.
* `shared_factor`: the denominator `1 − X_2 X_3 − X_2 X_5`. The bases are `6` and `10`; the trace at
  `2` is empty, the traces at `3` and `5` are the points `x(10)` and `x(6)`.
Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset I4Base.Operators
open CandidateI.Thin CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Trace.Examples
noncomputable section

open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Cover

variable {S : Alphabet}

/-- The monomials `X_i`, for `i` in a list of primes. -/
def axes {m : ℕ} (i : Fin m → S) : Fin m → S →₀ ℕ := fun k => Finsupp.single (i k) 1

theorem axes_ne {m : ℕ} (i : Fin m → S) (k : Fin m) : axes i k ≠ 0 := single_ne _

theorem index_axes {m : ℕ} (i : Fin m → S) (k : Fin m) : index S (axes i k) = (i k : ℕ) := by
  rw [axes, index_single, pow_one]

/-- `Λ` for `1/(1 − ∑_k X_{i_k})`: the simplex on the vertices `e_{i_k}`. -/
theorem axes_limiting (hs : PrimeSet S) (θ : Option Label) {m : ℕ} (i : Fin m → S) :
    limitingSupport (column θ fun _ : Unit => geo (axes i)) =
      convexHull ℝ (Set.range fun k => (Pi.single (i k) 1 : S → ℝ)) := by
  rw [geo_limiting hs θ (axes_ne i)]
  simp only [index_axes, xvec_prime hs]

/-- The trace at `p ∈ S` for `1/(1 − ∑_k X_{i_k})`: the simplex on the vertices `e_{i_k}`,
`i_k ≠ p`. -/
theorem axes_trace (hs : PrimeSet S) (θ : Option Label) {m : ℕ} (i : Fin m → S) (p : S) :
    trace (column θ fun _ : Unit => geo (axes i)) p =
      convexHull ℝ ((fun k => (Pi.single (i k) 1 : S → ℝ)) '' {k | i k ≠ p}) := by
  rw [geo_trace hs θ (axes_ne i)]
  simp only [index_axes, xvec_prime hs]
  congr 2
  ext k
  simp only [Set.mem_ofPred_eq]
  rw [Nat.prime_dvd_prime_iff_eq (hs p p.2) (hs _ (i k).2), Subtype.val_inj]
  exact not_congr eq_comm

theorem edge_infinite {i j : S} (h : i ≠ j) :
    (segment ℝ (Pi.single i 1 : S → ℝ) (Pi.single j 1)).Infinite := by
  refine (convex_segment _ _).isPreconnected.infinite_of_nontrivial
    ⟨_, left_mem_segment ℝ _ _, _, right_mem_segment ℝ _ _, fun e => ?_⟩
  have := congrFun e i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne h] at this
  exact one_ne_zero this

/-! ### Remark 9.4 (5) -/

/-- The alphabet `{2, 3, 5, 7}`. -/
abbrev four : Alphabet := {2, 3, 5, 7}

theorem four_prime : PrimeSet four := by
  intro p hp
  simp only [four, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

abbrev q2 : four := ⟨2, by simp⟩
abbrev q3 : four := ⟨3, by simp⟩
abbrev q5 : four := ⟨5, by simp⟩
abbrev q7 : four := ⟨7, by simp⟩

/-- The two symbols `1/(1 − X_2 − X_3)` and `1/(1 − X_5 − X_7)`. -/
def pairSymbols : Bool → RowRing four
  | false => geo (axes ![q2, q3])
  | true => geo (axes ![q5, q7])

theorem range_two {M : Type} (f : four → M) (i j : four) :
    (Set.range fun k => f ((![i, j] : Fin 2 → four) k)) = {f i, f j} := by
  ext y
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]

/-- An edge symbol `1/(1 − X_i − X_j)`: `Λ` is the edge; the trace is the other vertex at `i` and
at `j`, and the whole edge at the primes different from both. -/
theorem edge_symbol {i j : four} (h : i ≠ j) :
    let A := column (some Cons.labelOne) fun _ : Unit => geo (axes ![i, j])
    limitingSupport A = segment ℝ (Pi.single i 1) (Pi.single j 1) ∧
    trace A i = {Pi.single j 1} ∧ trace A j = {Pi.single i 1} ∧
    ∀ p : ℕ, p ≠ i → p ≠ j → trace A p = segment ℝ (Pi.single i 1) (Pi.single j 1) := by
  intro A
  have lim : limitingSupport A = segment ℝ (Pi.single i 1) (Pi.single j 1) := by
    rw [axes_limiting four_prime, range_two (fun i => (Pi.single i 1 : four → ℝ)),
      convexHull_pair]
  refine ⟨lim, ?_, ?_, fun p hi hj => ?_⟩
  · rw [axes_trace four_prime]
    have : {k : Fin 2 | (![i, j] : Fin 2 → four) k ≠ i} = {1} := by
      ext k
      fin_cases k
      · simp
      · simp [h.symm]
    rw [this, Set.image_singleton, convexHull_singleton]
    rfl
  · rw [axes_trace four_prime]
    have : {k : Fin 2 | (![i, j] : Fin 2 → four) k ≠ j} = {0} := by
      ext k
      fin_cases k
      · simp [h]
      · simp
    rw [this, Set.image_singleton, convexHull_singleton]
    rfl
  · refine Set.Subset.antisymm (lim ▸ fun _ hx => hx.1) fun x hx => ⟨lim ▸ hx, fun hp => ?_⟩
    obtain ⟨u, w, -, -, -, rfl⟩ := hx
    have h1 : (⟨p, hp⟩ : four) ≠ i := fun e => hi (congrArg Subtype.val e)
    have h2 : (⟨p, hp⟩ : four) ≠ j := fun e => hj (congrArg Subtype.val e)
    simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]

/-- **Remark 9.4 (5)** (label `thinscope`). Let `F_{23}`, `F_{57}` vanish at `0` and satisfy
`f = z/(1−z) + V_2 f + V_3 f` and `f = z/(1−z) + V_5 f + V_7 f`.
* They have the symbols `1/(1 − X_2 − X_3)` and `1/(1 − X_5 − X_7)` at `Θ_{0,1}`, over the alphabet
  `{2, 3, 5, 7}`.
* The trace of `F_{23}` at `2` is `{e_3}` and the trace of `F_{57}` at `5` is `{e_7}`.
* The limiting support of the pair is `[e_2, e_3] ∪ [e_5, e_7]`.
* Every trace of the pair contains one of these edges, so it is infinite. -/
theorem pair_traces {F₂₃ F₅₇ : Series} (h₂₃ : PowerSeries.constantCoeff F₂₃ = 0)
    (h₅₇ : PowerSeries.constantCoeff F₅₇ = 0)
    (e₂₃ : F₂₃ = (PowerSeries.mk fun n => if n = 0 then (0 : K) else 1) + V 2 F₂₃ + V 3 F₂₃)
    (e₅₇ : F₅₇ = (PowerSeries.mk fun n => if n = 0 then (0 : K) else 1) + V 5 F₅₇ + V 7 F₅₇) :
    let A := column (some Cons.labelOne) pairSymbols
    F₂₃ = action four_prime (A false) ∧ F₅₇ = action four_prime (A true) ∧
    (∀ i j, RegularOperator four (A i j)) ∧
    trace (column (some Cons.labelOne) fun _ : Unit => pairSymbols false) 2 = {Pi.single q3 1} ∧
    trace (column (some Cons.labelOne) fun _ : Unit => pairSymbols true) 5 = {Pi.single q7 1} ∧
    limitingSupport A = segment ℝ (Pi.single q2 1) (Pi.single q3 1) ∪
      segment ℝ (Pi.single q5 1) (Pi.single q7 1) ∧
    ∀ p : ℕ, (segment ℝ (Pi.single q2 1) (Pi.single q3 1) ⊆ trace A p ∨
      segment ℝ (Pi.single q5 1) (Pi.single q7 1) ⊆ trace A p) ∧ ¬ (trace A p).Finite := by
  intro A
  have h1 : q2 ≠ q3 := by simp
  have h2 : q5 ≠ q7 := by simp
  obtain ⟨l1, t1, -, o1⟩ := edge_symbol h1
  obtain ⟨l2, t2, -, o2⟩ := edge_symbol h2
  have cover : ∀ p : ℕ, segment ℝ (Pi.single q2 1) (Pi.single q3 1) ⊆ trace A p ∨
      segment ℝ (Pi.single q5 1) (Pi.single q7 1) ⊆ trace A p := by
    intro p
    rw [trace_pair]
    by_cases h : p = 2 ∨ p = 3
    · right
      refine (o2 p ?_ ?_).ge.trans Set.subset_union_right <;> rcases h with rfl | rfl <;> simp
    · left
      push Not at h
      exact (o1 p h.1 h.2).ge.trans Set.subset_union_left
  refine ⟨?_, ?_, column_regular _ ?_, t1, t2, ?_, fun p => ⟨cover p, ?_⟩⟩
  · refine action_geo four_prime _ (axes_ne _) h₂₃ ?_
    rw [Fin.sum_univ_two, index_axes, index_axes, Cons.basisSeed_one, ← add_assoc]
    exact e₂₃
  · refine action_geo four_prime _ (axes_ne _) h₅₇ ?_
    rw [Fin.sum_univ_two, index_axes, index_axes, Cons.basisSeed_one, ← add_assoc]
    exact e₅₇
  · rintro (_ | _)
    · exact geo_regular (axes_ne _)
    · exact geo_regular (axes_ne _)
  · rw [limiting_pair]
    exact congrArg₂ _ l1 l2
  · rcases cover p with h | h
    · exact fun fin => edge_infinite h1 (fin.subset h)
    · exact fun fin => edge_infinite h2 (fin.subset h)

/-! ### Remark 9.4 (6) -/

theorem range_three {M : Type} (f : three → M) :
    (Set.range fun k => f ((![p2, p3, p5] : Fin 3 → three) k)) = Set.range f := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩
    rcases three_cases i with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The simplex `Δ_S` is the hull of its vertices. -/
theorem simplex_eq (S : Alphabet) :
    Fam.simplex S = convexHull ℝ (Set.range fun i : S => (Pi.single i 1 : S → ℝ)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ ?_)
  · rintro y ⟨h0, h1⟩
    have e : y = ∑ i, y i • (Pi.single i 1 : S → ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => h0 i) h1 fun i _ =>
      subset_convexHull ℝ _ ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun j => ?_, by simp⟩
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
    refine ⟨fun j => add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hb (hy0 j)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx1, hy1, mul_one, hab]

/-- **Remark 9.4 (6)** (label `thinscope`), the solutions of `(1 − V_2 − V_3 − V_5) f = Θ`, for
`Θ = ι` (`θ = none`), `Θ = Θ_{0,1}` (`θ = some labelOne`) and every other seed.
* The symbol of `f` is `1/(1 − X_2 − X_3 − X_5)` at `Θ`.
* The support is the set of all `2^a 3^b 5^c` and the limiting support is `Δ_{2,3,5}`.
* The trace at `2`, `3` or `5` is the opposite edge; at any other prime it is the whole simplex. No
  trace is finite. -/
theorem simplex_traces (θ : Option Label) {F : Series} (hF0 : PowerSeries.constantCoeff F = 0)
    (hF : F = basisSeed θ + V 2 F + V 3 F + V 5 F) :
    let A := column θ fun _ : Unit => geo (axes ![p2, p3, p5])
    F = action three_prime (A ()) ∧ (∀ i j, RegularOperator three (A i j)) ∧
    listSupport A = {s | ∃ a b c : ℕ, s = 2 ^ a * 3 ^ b * 5 ^ c} ∧
    limitingSupport A = Fam.simplex three ∧
    trace A 2 = segment ℝ (Pi.single p3 1) (Pi.single p5 1) ∧
    trace A 3 = segment ℝ (Pi.single p2 1) (Pi.single p5 1) ∧
    trace A 5 = segment ℝ (Pi.single p2 1) (Pi.single p3 1) ∧
    (∀ p : ℕ, p ∉ three → trace A p = Fam.simplex three) ∧
    ∀ p : ℕ, ¬ (trace A p).Finite := by
  intro A
  have h23 : p2 ≠ p3 := by simp
  have h25 : p2 ≠ p5 := by simp
  have h35 : p3 ≠ p5 := by simp
  have lim : limitingSupport A = Fam.simplex three := by
    rw [axes_limiting three_prime, range_three (fun i => (Pi.single i 1 : three → ℝ)), simplex_eq]
  have t : ∀ (p : three) (a b : Fin 3), {k : Fin 3 | (![p2, p3, p5] : Fin 3 → three) k ≠ p} = {a, b} →
      trace A p = segment ℝ (Pi.single ((![p2, p3, p5] : Fin 3 → three) a) 1)
        (Pi.single ((![p2, p3, p5] : Fin 3 → three) b) 1) := by
    intro p a b h
    rw [axes_trace three_prime, h, Set.image_pair, convexHull_pair]
  have t2 : trace A 2 = segment ℝ (Pi.single p3 1) (Pi.single p5 1) :=
    t p2 1 2 (by ext k; fin_cases k <;> simp)
  have t3 : trace A 3 = segment ℝ (Pi.single p2 1) (Pi.single p5 1) :=
    t p3 0 2 (by ext k; fin_cases k <;> simp)
  have t5 : trace A 5 = segment ℝ (Pi.single p2 1) (Pi.single p3 1) :=
    t p5 0 1 (by ext k; fin_cases k <;> simp)
  have out : ∀ p : ℕ, p ∉ three → trace A p = Fam.simplex three := fun p hp => by
    rw [trace_outside A hp, lim]
  refine ⟨?_, column_regular _ fun _ => geo_regular (axes_ne _), ?_, lim, t2, t3, t5, out,
    fun p => ?_⟩
  · refine action_geo three_prime _ (axes_ne _) hF0 ?_
    rw [Fin.sum_univ_three, index_axes, index_axes, index_axes, ← add_assoc, ← add_assoc]
    exact hF
  · rw [geo_list three_prime _ (axes_ne _)]
    ext s
    simp only [Fin.prod_univ_three, index_axes, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n 0, n 1, n 2, rfl⟩
    · rintro ⟨a, b, c, rfl⟩
      exact ⟨![a, b, c], rfl⟩
  · by_cases hp : p ∈ three
    · rcases three_cases ⟨p, hp⟩ with h | h | h <;> obtain rfl := congrArg Subtype.val h
      · exact t2 ▸ edge_infinite h35
      · exact t3 ▸ edge_infinite h25
      · exact t5 ▸ edge_infinite h23
    · rw [out p hp, simplex_eq]
      refine fun fin => edge_infinite h23 (fin.subset ?_)
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ ⟨p2, rfl⟩)
        (subset_convexHull ℝ _ ⟨p3, rfl⟩)

/-! ### The weight `ν_2 ν_3 ν_5` -/

/-- The symbol `∏_{q ∈ S} X_q/(1 − X_q)`, expanded at the origin. -/
def weightSymbol (S : Alphabet) : RowRing S :=
  ∏ q : S, (MvPowerSeries.X q * (1 - MvPowerSeries.X q)⁻¹)

theorem constantCoeff_one_sub_X (q : S) :
    MvPowerSeries.constantCoeff (1 - MvPowerSeries.X q : RowRing S) = 1 := by
  rw [map_sub, map_one, MvPowerSeries.constantCoeff_X, sub_zero]

/-- The partial products of `weightSymbol`. -/
theorem coeff_weight_aux (T : Finset S) (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (∏ q ∈ T, (MvPowerSeries.X q * (1 - MvPowerSeries.X q)⁻¹ : RowRing S)) =
      if (∀ q ∈ T, 1 ≤ a q) ∧ ∀ q ∉ T, a q = 0 then 1 else 0 := by
  induction T using Finset.induction_on generalizing a with
  | empty =>
    rw [Finset.prod_empty, MvPowerSeries.coeff_one]
    congr 1
    simp [Finsupp.ext_iff]
  | insert q T hq ih =>
    let G : RowRing S := fun a => if (∀ x ∈ insert q T, 1 ≤ a x) ∧ ∀ x ∉ insert q T, a x = 0 then 1 else 0
    have hG : ∀ a, MvPowerSeries.coeff a G =
        if (∀ x ∈ insert q T, 1 ≤ a x) ∧ ∀ x ∉ insert q T, a x = 0 then 1 else 0 := fun _ => rfl
    set H : RowRing S := ∏ q ∈ T, (MvPowerSeries.X q * (1 - MvPowerSeries.X q)⁻¹ : RowRing S)
    have shift : ∀ (F : RowRing S) (a : S →₀ ℕ), MvPowerSeries.coeff a (MvPowerSeries.X q * F) =
        if 1 ≤ a q then MvPowerSeries.coeff (a - Finsupp.single q 1) F else 0 := by
      intro F a
      rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
      simp only [Finsupp.single_le_iff, one_mul]
    have key : G * (1 - MvPowerSeries.X q) = MvPowerSeries.X q * H := by
      ext a
      rw [mul_sub, mul_one, map_sub, mul_comm G, shift, shift, hG, hG, ih]
      have hne : ∀ x, x ≠ q → (a - Finsupp.single q 1 : S →₀ ℕ) x = a x := fun x hx => by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hx, Nat.sub_zero]
      have heq : (a - Finsupp.single q 1 : S →₀ ℕ) q = a q - 1 := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      have e1 : ∀ b : S →₀ ℕ, ((∀ x ∈ insert q T, 1 ≤ b x) ∧ ∀ x ∉ insert q T, b x = 0) ↔
          1 ≤ b q ∧ (∀ x ∈ T, 1 ≤ b x) ∧ ∀ x, x ≠ q → x ∉ T → b x = 0 := by
        intro b
        simp only [Finset.mem_insert, forall_eq_or_imp, not_or, and_imp, and_assoc]
      have e2 : ((∀ x ∈ T, 1 ≤ (a - Finsupp.single q 1 : S →₀ ℕ) x) ∧
          ∀ x ∉ T, (a - Finsupp.single q 1 : S →₀ ℕ) x = 0) ↔
          a q - 1 = 0 ∧ (∀ x ∈ T, 1 ≤ a x) ∧ ∀ x, x ≠ q → x ∉ T → a x = 0 := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨heq ▸ h2 q hq, fun x hx => ?_, fun x hx hxT => ?_⟩
          · rw [← hne x (fun e => hq (e ▸ hx))]; exact h1 x hx
          · rw [← hne x hx]; exact h2 x hxT
        · rintro ⟨h0, h1, h2⟩
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · rw [hne x (fun e => hq (e ▸ hx))]; exact h1 x hx
          · by_cases e : x = q
            · rw [e, heq]; exact h0
            · rw [hne x e]; exact h2 x e hx
      have e3 : ((∀ x ∈ T, 1 ≤ (a - Finsupp.single q 1 : S →₀ ℕ) x) ∧
          ∀ x, x ≠ q → x ∉ T → (a - Finsupp.single q 1 : S →₀ ℕ) x = 0) ↔
          (∀ x ∈ T, 1 ≤ a x) ∧ ∀ x, x ≠ q → x ∉ T → a x = 0 := by
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨fun x hx => by rw [← hne x (fun e => hq (e ▸ hx))]; exact h1 x hx,
            fun x hx hxT => by rw [← hne x hx]; exact h2 x hx hxT⟩
        · rintro ⟨h1, h2⟩
          exact ⟨fun x hx => by rw [hne x (fun e => hq (e ▸ hx))]; exact h1 x hx,
            fun x hx hxT => by rw [hne x hx]; exact h2 x hx hxT⟩
      obtain ⟨P, hP⟩ : ∃ P : Prop,
          ((∀ x ∈ T, 1 ≤ a x) ∧ ∀ x, x ≠ q → x ∉ T → a x = 0) ↔ P := ⟨_, Iff.rfl⟩
      simp only [e1, e2, e3, heq, hP]
      by_cases hr : P
      · rcases Nat.lt_or_ge (a q) 1 with h | h
        · have h0 : a q = 0 := by omega
          simp [h0]
        · rcases Nat.lt_or_ge (a q) 2 with h' | h'
          · have h1 : a q = 1 := by omega
            simp [hr, h1]
          · obtain ⟨n, hn⟩ : ∃ n, a q = n + 2 := ⟨a q - 2, by omega⟩
            simp [hr, hn]
      · simp [hr]
    rw [Finset.prod_insert hq, ← hG a]
    congr 1
    have u : MvPowerSeries.constantCoeff (1 - MvPowerSeries.X q : RowRing S) ≠ 0 := by
      rw [constantCoeff_one_sub_X]; exact one_ne_zero
    calc MvPowerSeries.X q * (1 - MvPowerSeries.X q)⁻¹ * H
        = MvPowerSeries.X q * H * (1 - MvPowerSeries.X q)⁻¹ := by ring
      _ = G * ((1 - MvPowerSeries.X q) * (1 - MvPowerSeries.X q)⁻¹) := by rw [← key, mul_assoc]
      _ = G := by rw [MvPowerSeries.mul_inv_cancel _ u, mul_one]

/-- The coefficients of `∏ X_q/(1 − X_q)`: `1` at the exponents with all entries positive. -/
theorem coeff_weightSymbol (a : S →₀ ℕ) :
    MvPowerSeries.coeff a (weightSymbol S) = if ∀ q, 1 ≤ a q then 1 else 0 := by
  rw [weightSymbol, coeff_weight_aux]
  simp

/-- `s(a) ∣ n` exactly when `a ≤ ν(n)`. -/
theorem index_dvd (hs : PrimeSet S) {n : ℕ} (hn : n ≠ 0) (a : S →₀ ℕ) :
    index S a ∣ n ↔ ∀ q : S, a q ≤ n.factorization q := by
  rw [← Nat.factorization_le_iff_dvd (Cons.index_pos hs a).ne' hn]
  constructor
  · intro h q
    have h1 := h q
    rwa [indexFactor hs a q] at h1
  · intro h p
    by_cases hp : p ∈ S
    · exact (indexFactor hs a ⟨p, hp⟩).trans_le (h ⟨p, hp⟩)
    · have h0 : (index S a).factorization p = 0 := by
        rw [← dil_eq_index, ← Finsupp.notMem_support_iff, Nat.support_factorization]
        intro h1
        rw [← Nat.support_factorization, Fam.dil_factorization S (fun ℓ h => hs ℓ h)] at h1
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h1)
        exact hp q.2
      rw [h0]
      exact Nat.zero_le _

/-- **Remark 9.4 (6), the weight of Theorem B**: at the seed `Θ_{0,1}` the function of the symbol
`∏_{q ∈ S} X_q/(1 − X_q)` is `∑_{n ≥ 1} (∏_{q ∈ S} ν_q(n)) z^n`: the coefficient of `z^n` counts the
`a ≤ ν(n)` with all `a_q ≥ 1`. For `S = {2, 3, 5}` this is the weight `ν_2 ν_3 ν_5`.
Difference: every finite set of primes. -/
theorem weight_symbol (hs : PrimeSet S) (n : ℕ) :
    PowerSeries.coeff n (action hs (column (some Cons.labelOne)
      (fun _ : Unit => weightSymbol S) ())) =
      if n = 0 then (0 : K) else ∏ q : S, (n.factorization q : K) := by
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply, action_zero]
  rw [ite_eq_right hn, CandidateI.PrincipalFamily.action_coefficients]
  have uniq : (univ : Finset (({some Cons.labelOne} : Labels) : Type)) =
      {⟨some Cons.labelOne, Finset.mem_singleton_self _⟩} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Finset.mem_singleton.mp j.2)
  rw [uniq, Finset.sum_singleton]
  -- the exponents that contribute
  let J : Finset (S →₀ ℕ) := (Fintype.piFinset fun q : S => Finset.Icc 1 (n.factorization q)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding
  have term : ∀ a : S →₀ ℕ, MvPowerSeries.coeff a (weightSymbol S) *
      PowerSeries.coeff n (V (index S a) (basisSeed (some Cons.labelOne))) =
      if a ∈ J then 1 else 0 := by
    intro a
    have hJ : a ∈ J ↔ ∀ q, 1 ≤ a q ∧ a q ≤ n.factorization q := by
      simp only [J, Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset, Finset.mem_Icc,
        Finsupp.equivFunOnFinite_apply]
    have hV : PowerSeries.coeff n (V (index S a) (basisSeed (some Cons.labelOne))) =
        if index S a ∣ n then (1 : K) else 0 := by
      rw [Cons.basisSeed_one]
      by_cases hd : index S a ∣ n
      · obtain ⟨m, hm⟩ := hd
        have hm0 : m ≠ 0 := by rintro rfl; exact hn (by rw [hm, mul_zero])
        have ha0 := Cons.index_pos hs a
        simp [V, hm, ha0.ne', Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)]
      · simp [V, hd]
    rw [coeff_weightSymbol, hV]
    have hdvd := index_dvd hs hn a
    by_cases h1 : ∀ q, 1 ≤ a q <;> by_cases h2 : ∀ q : S, a q ≤ n.factorization q
    · rw [ite_eq_left h1, ite_eq_left (hdvd.mpr h2), ite_eq_left (hJ.mpr fun q => ⟨h1 q, h2 q⟩), one_mul]
    · rw [ite_eq_right (fun h => h2 (hdvd.mp h)), ite_eq_right (fun h => h2 fun q => (hJ.mp h q).2), mul_zero]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 fun q => (hJ.mp h q).1), zero_mul]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 fun q => (hJ.mp h q).1), zero_mul]
  change ∑ᶠ a : S →₀ ℕ, MvPowerSeries.coeff a (weightSymbol S) *
      PowerSeries.coeff n (V (index S a) (basisSeed (some Cons.labelOne))) = _
  rw [finsum_congr term, finsum_eq_sum_of_support_subset (s := J) _ (by
    intro a ha
    by_contra h
    exact ha (ite_eq_right h))]
  rw [Finset.sum_congr rfl fun a ha => ite_eq_left ha, Finset.sum_const, nsmul_one, Finset.card_map,
    Fintype.card_piFinset, Nat.cast_prod]
  exact Finset.prod_congr rfl fun q _ => by rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- The support and the limiting support of the weight symbol for `S ≠ ∅`: all dilations with every
exponent positive; `Λ` is the whole simplex. -/
theorem weight_limiting (hs : PrimeSet S) :
    let A := column (some Cons.labelOne) fun _ : Unit => weightSymbol S
    listSupport A = {s | ∃ a : S →₀ ℕ, (∀ q, 1 ≤ a q) ∧ s = index S a} ∧
    limitingSupport A = Fam.simplex S := by
  intro A
  have sup : listSupport A = {s | ∃ a : S →₀ ℕ, (∀ q, 1 ≤ a q) ∧ s = index S a} := by
    rw [listSupport_column]
    ext s
    simp only [coeff_weightSymbol, Set.mem_ofPred_eq, exists_const]
    refine exists_congr fun a => and_congr_left fun _ => ?_
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => one_ne_zero⟩
    · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
  refine ⟨sup, ?_⟩
  -- products of all primes times an arbitrary product of powers
  let e := Fintype.equivFin S
  let b : Fin (Fintype.card S) → ℕ := fun k => (e.symm k : ℕ)
  have hb : ∀ k, 2 ≤ b k := fun k => (hs _ (e.symm k).2).two_le
  have hf0 : (∏ q : S, (q : ℕ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => (hs q q.2).ne_zero
  have h := limSupport_cone hs b hb hf0
  have e1 : {s | ∃ k : Fin (Fintype.card S) → ℕ, s = (∏ i, b i ^ k i) * ∏ q : S, (q : ℕ)} =
      listSupport A := by
    rw [sup]
    have re : ∀ g : S → ℕ, ∏ k, b k ^ g (e.symm k) = ∏ q : S, (q : ℕ) ^ g q := fun g =>
      Equiv.prod_comp e.symm fun q : S => (q : ℕ) ^ g q
    ext s
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨Finsupp.equivFunOnFinite.symm fun q => k (e q) + 1, fun q => by simp, ?_⟩
      have := re fun q => k (e q)
      simp only [Equiv.apply_symm_apply] at this
      rw [this, ← Finset.prod_mul_distrib]
      unfold index
      exact Finset.prod_congr rfl fun q _ => by simp [pow_succ]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun k => a (e.symm k) - 1, ?_⟩
      rw [re fun q => a q - 1, ← Finset.prod_mul_distrib]
      unfold index
      exact Finset.prod_congr rfl fun q _ => by rw [← pow_succ, Nat.sub_add_cancel (ha q)]
  rw [limitingSupport_eq, ← e1, h, simplex_eq]
  congr 1
  ext y
  simp only [b, xvec_prime hs, Set.mem_range]
  exact ⟨fun ⟨k, hk⟩ => ⟨_, hk⟩, fun ⟨q, hq⟩ => ⟨e q, by simpa using hq⟩⟩

/-! ### Bases with a common prime -/

/-- The denominator `Δ = 1 − X_2 X_3 − X_2 X_5`: its two bases are `6` and `10`. -/
def sharedExponents : Fin 2 → three →₀ ℕ :=
  ![Finsupp.single p2 1 + Finsupp.single p3 1, Finsupp.single p2 1 + Finsupp.single p5 1]

theorem shared_ne (k : Fin 2) : sharedExponents k ≠ 0 := by
  intro h
  have := DFunLike.congr_fun h p2
  fin_cases k <;> simp [sharedExponents] at this

theorem shared_index : index three (sharedExponents 0) = 6 ∧ index three (sharedExponents 1) = 10 := by
  constructor <;> simp [sharedExponents, indexAdd, index_single]

/-- **An empty trace in two directions.** The symbol `1/(1 − X_2 X_3 − X_2 X_5)` has the support
`{6^i 10^j}` and the limiting support `[x(6), x(10)]`. The prime `2` divides both bases, and the trace
at `2` is empty; at `3` it is `{x(10)}` and at `5` it is `{x(6)}`. -/
theorem shared_factor (θ : Option Label) :
    let A := column θ fun _ : Unit => geo sharedExponents
    listSupport A = {s | ∃ i j : ℕ, s = 6 ^ i * 10 ^ j} ∧
    limitingSupport A = segment ℝ (Fam.xvec three 6) (Fam.xvec three 10) ∧
    trace A 2 = ∅ ∧ trace A 3 = {Fam.xvec three 10} ∧ trace A 5 = {Fam.xvec three 6} := by
  intro A
  have hs := three_prime
  obtain ⟨h6, h10⟩ := shared_index
  have ix : ∀ k, index three (sharedExponents k) = (![6, 10] : Fin 2 → ℕ) k := by
    intro k
    fin_cases k
    · exact h6
    · exact h10
  have t : ∀ p : three, trace A p = convexHull ℝ ((fun k => Fam.xvec three ((![6, 10] : Fin 2 → ℕ) k)) ''
      {k | ¬ (p : ℕ) ∣ (![6, 10] : Fin 2 → ℕ) k}) := by
    intro p
    have := geo_trace hs θ shared_ne p
    simp only [ix] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [geo_list hs θ shared_ne]
    ext s
    simp only [Fin.prod_univ_two, h6, h10, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n 0, n 1, rfl⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨![i, j], rfl⟩
  · rw [geo_limiting hs θ shared_ne, ← convexHull_pair]
    congr 1
    ext y
    simp only [Set.mem_range, Fin.exists_fin_two, h6, h10, Set.mem_insert_iff,
      Set.mem_singleton_iff, eq_comm]
  · have : {k : Fin 2 | ¬ ((p2 : three) : ℕ) ∣ (![6, 10] : Fin 2 → ℕ) k} = ∅ := by
      ext k
      fin_cases k <;> simp
    have h := t p2
    rw [this, Set.image_empty, convexHull_empty] at h
    exact h
  · have : {k : Fin 2 | ¬ ((p3 : three) : ℕ) ∣ (![6, 10] : Fin 2 → ℕ) k} = {1} := by
      ext k
      fin_cases k <;> simp
    have h := t p3
    rw [this, Set.image_singleton, convexHull_singleton] at h
    exact h
  · have : {k : Fin 2 | ¬ ((p5 : three) : ℕ) ∣ (![6, 10] : Fin 2 → ℕ) k} = {0} := by
      ext k
      fin_cases k <;> simp
    have h := t p5
    rw [this, Set.image_singleton, convexHull_singleton] at h
    exact h

end
end CandidateI.Trace.Examples
