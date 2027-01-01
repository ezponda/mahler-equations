import CandidateI.Trace.Examples
import Mathlib.Topology.Connected.Clopen

/-!
# Three bases: a finite trace without a strict cover

Article I, `thin.tex`, Remark `thinscope` (4), last sentence, and the paragraph "Three bases".

* `merge`: a finite cover of a connected set `Λ` of the simplex by regions `{x ≥ b_i}`, `b_i ≥ 0`,
  `‖b_i‖₁ ≤ 1`, reduces to a single region of no greater total cost `∑ (1 - ‖b_i‖₁)`.
* `no_cover`: if in addition every coordinate vanishes somewhere on `Λ`, the total cost is at least
  one: there is no strict cover.
* `three_bases`: the solution of `F(z) = z/(1 - z) + F(z^6) + F(z^10) + F(z^15)`: its symbol, the
  triangle `Λ`, the traces `{x(15)}`, `{x(10)}`, `{x(6)}` at `2`, `3`, `5`, and the absence of a
  strict cover, that is, of the anchors in the hypotheses of Theorem 6.3.
Uses: none.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto MvPolynomial Finset I4Base.Operators
open CandidateI.Thin CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Trace.NoCover
noncomputable section

open CandidateI.Trace.Cones CandidateI.Trace.Entries CandidateI.Trace.Cover

/-! ### Merging the regions of a cover -/

variable {P : Type} [Fintype P]

omit [Fintype P] in
theorem region_closed (b : P → ℝ) : IsClosed {x : P → ℝ | ∀ p, b p ≤ x p} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun p => isClosed_le continuous_const (continuous_apply p)

/-- The cost of `min(b, b')` is at most the sum of the two costs when the regions meet in the
simplex. -/
theorem cost_min {b b' x : P → ℝ} (h : ∀ p, b p ≤ x p) (h' : ∀ p, b' p ≤ x p)
    (sum : ∑ p, x p = 1) :
    1 - ∑ p, min (b p) (b' p) ≤ (1 - ∑ p, b p) + (1 - ∑ p, b' p) := by
  have h1 : ∑ p, max (b p) (b' p) ≤ 1 := by
    rw [← sum]
    exact Finset.sum_le_sum fun p _ => max_le (h p) (h' p)
  have h2 : ∑ p, min (b p) (b' p) + ∑ p, max (b p) (b' p) = ∑ p, b p + ∑ p, b' p := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => min_add_max _ _
  linarith

/-- **Merging.** A finite cover of a connected `Λ` reduces to one region of no greater cost. -/
theorem merge {Λ : Set (P → ℝ)} (conn : IsPreconnected Λ) (nonempty : Λ.Nonempty)
    (sum : ∀ x ∈ Λ, ∑ p, x p = 1) {ι : Type} (n : ℕ) :
    ∀ (J : Finset ι) (b : ι → P → ℝ), J.card = n → (∀ i ∈ J, ∀ p, 0 ≤ b i p) →
      (∀ i ∈ J, ∑ p, b i p ≤ 1) → (∀ x ∈ Λ, ∃ i ∈ J, ∀ p, b i p ≤ x p) →
      ∃ c : P → ℝ, (∀ p, 0 ≤ c p) ∧ (∀ x ∈ Λ, ∀ p, c p ≤ x p) ∧
        1 - ∑ p, c p ≤ ∑ i ∈ J, (1 - ∑ p, b i p) := by
  induction n with
  | zero =>
    intro J b card _ _ cover
    obtain ⟨x, hx⟩ := nonempty
    obtain ⟨i, hi, -⟩ := cover x hx
    rw [Finset.card_eq_zero.mp card] at hi
    exact absurd hi (Finset.notMem_empty i)
  | succ n ih =>
    intro J b card pos le cover
    have cost : ∀ i ∈ J, 0 ≤ 1 - ∑ p, b i p := fun i hi => sub_nonneg.mpr (le i hi)
    by_cases miss : ∃ i ∈ J, ∀ x ∈ Λ, ¬ ∀ p, b i p ≤ x p
    · -- a region that misses `Λ`
      obtain ⟨i, hi, hm⟩ := miss
      obtain ⟨c, h1, h2, h3⟩ := ih (J.erase i) b (by rw [Finset.card_erase_of_mem hi, card]; rfl)
        (fun j hj => pos j (Finset.mem_of_mem_erase hj))
        (fun j hj => le j (Finset.mem_of_mem_erase hj)) (fun x hx => by
          obtain ⟨j, hj, h⟩ := cover x hx
          exact ⟨j, Finset.mem_erase.mpr ⟨fun e => hm x hx (e ▸ h), hj⟩, h⟩)
      refine ⟨c, h1, h2, h3.trans ?_⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun j hj _ => cost j hj
    · push Not at miss
      obtain ⟨i, hi⟩ : J.Nonempty := by
        rw [← Finset.card_pos, card]
        exact Nat.succ_pos n
      rcases (J.erase i).eq_empty_or_nonempty with emp | ⟨j₀, hj₀⟩
      · -- one region
        have only : ∀ j ∈ J, j = i := fun j hj => by
          by_contra hne
          have : j ∈ J.erase i := Finset.mem_erase.mpr ⟨hne, hj⟩
          rw [emp] at this
          exact Finset.notMem_empty j this
        refine ⟨b i, pos i hi, fun x hx => ?_, ?_⟩
        · obtain ⟨j, hj, h⟩ := cover x hx
          rwa [only j hj] at h
        · exact Finset.single_le_sum (f := fun j => 1 - ∑ p, b j p) cost hi
      · -- two regions that meet on `Λ`
        have closed : IsClosed (⋃ j ∈ J.erase i, {x : P → ℝ | ∀ p, b j p ≤ x p}) :=
          (J.erase i).finite_toSet.isClosed_biUnion fun j _ => region_closed (b j)
        have cov : Λ ⊆ {x : P → ℝ | ∀ p, b i p ≤ x p} ∪
            ⋃ j ∈ J.erase i, {x : P → ℝ | ∀ p, b j p ≤ x p} := by
          intro x hx
          obtain ⟨j, hj, h⟩ := cover x hx
          by_cases e : j = i
          · exact Or.inl (e ▸ h)
          · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨e, hj⟩) h)
        obtain ⟨x₁, hx₁, hb₁⟩ := miss i hi
        obtain ⟨x₂, hx₂, hb₂⟩ := miss j₀ (Finset.mem_of_mem_erase hj₀)
        obtain ⟨x, hx, hxi, hxj⟩ := isPreconnected_closed_iff.mp conn _ _ (region_closed (b i))
          closed cov ⟨x₁, hx₁, hb₁⟩ ⟨x₂, hx₂, Set.mem_biUnion hj₀ hb₂⟩
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hxj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hjJ : j ∈ J := Finset.mem_of_mem_erase hj
        have hiJ : i ∈ J.erase j := Finset.mem_erase.mpr ⟨hji.symm, hi⟩
        let b' : ι → P → ℝ := fun k => if k = i then fun p => min (b i p) (b j p) else b k
        have b'i : b' i = fun p => min (b i p) (b j p) := ite_eq_left rfl
        have b'k : ∀ k, k ≠ i → b' k = b k := fun k hk => ite_eq_right hk
        obtain ⟨c, h1, h2, h3⟩ := ih (J.erase j) b'
          (by rw [Finset.card_erase_of_mem hjJ, card]; rfl)
          (fun k hk p => by
            by_cases e : k = i
            · rw [e, b'i]
              exact le_min (pos i hi p) (pos j hjJ p)
            · rw [b'k k e]
              exact pos k (Finset.mem_of_mem_erase hk) p)
          (fun k hk => by
            by_cases e : k = i
            · rw [e, b'i]
              exact (Finset.sum_le_sum fun p _ => min_le_left _ _).trans (le i hi)
            · rw [b'k k e]
              exact le k (Finset.mem_of_mem_erase hk))
          (fun y hy => by
            obtain ⟨k, hk, h⟩ := cover y hy
            by_cases e : k = i ∨ k = j
            · refine ⟨i, hiJ, fun p => ?_⟩
              rw [b'i]
              rcases e with rfl | rfl
              · exact (min_le_left _ _).trans (h p)
              · exact (min_le_right _ _).trans (h p)
            · push Not at e
              refine ⟨k, Finset.mem_erase.mpr ⟨e.2, hk⟩, ?_⟩
              rw [b'k k e.1]
              exact h)
        refine ⟨c, h1, h2, h3.trans ?_⟩
        rw [← Finset.add_sum_erase _ _ hiJ, b'i, ← Finset.add_sum_erase J _ hjJ,
          ← Finset.add_sum_erase (J.erase j) (fun k => 1 - ∑ p, b k p) hiJ]
        have rest : ∑ k ∈ (J.erase j).erase i, (1 - ∑ p, b' k p) =
            ∑ k ∈ (J.erase j).erase i, (1 - ∑ p, b k p) :=
          Finset.sum_congr rfl fun k hk => by rw [b'k k (Finset.mem_erase.mp hk).1]
        rw [rest]
        have := cost_min hxi hxj (sum x hx)
        linarith

/-- **No strict cover.** Let `Λ` be a nonempty connected subset of the simplex on which every
coordinate vanishes somewhere. Every finite cover of `Λ` by regions `{x ≥ b_i}` with `b_i ≥ 0`,
`‖b_i‖₁ ≤ 1`, has total cost `∑ (1 - ‖b_i‖₁) ≥ 1`. -/
theorem no_cover {Λ : Set (P → ℝ)} (conn : IsPreconnected Λ) (nonempty : Λ.Nonempty)
    (sum : ∀ x ∈ Λ, ∑ p, x p = 1) (zero : ∀ p, ∃ x ∈ Λ, x p = 0) {ι : Type} [Fintype ι]
    (b : ι → P → ℝ) (pos : ∀ i p, 0 ≤ b i p) (le : ∀ i, ∑ p, b i p ≤ 1)
    (cover : ∀ x ∈ Λ, ∃ i, ∀ p, b i p ≤ x p) : 1 ≤ ∑ i, (1 - ∑ p, b i p) := by
  obtain ⟨c, h1, h2, h3⟩ := merge conn nonempty sum _ univ b rfl (fun i _ => pos i)
    (fun i _ => le i) fun x hx => by
      obtain ⟨i, h⟩ := cover x hx
      exact ⟨i, Finset.mem_univ i, h⟩
  have c0 : ∀ p, c p = 0 := fun p => by
    obtain ⟨x, hx, h⟩ := zero p
    exact le_antisymm (h ▸ h2 x hx p) (h1 p)
  simpa [c0] using h3

/-! ### The bases 6, 10, 15 -/

/-- The exponents of `6`, `10`, `15`. -/
def baseExponents : Fin 3 → three →₀ ℕ :=
  ![Finsupp.single p2 1 + Finsupp.single p3 1, Finsupp.single p2 1 + Finsupp.single p5 1,
    Finsupp.single p3 1 + Finsupp.single p5 1]

theorem base_index (k : Fin 3) :
    index three (baseExponents k) = (![6, 10, 15] : Fin 3 → ℕ) k := by
  fin_cases k <;> simp [baseExponents, indexAdd, index_single]

theorem base_ne (k : Fin 3) : baseExponents k ≠ 0 := by
  intro h
  have h1 := base_index k
  rw [h] at h1
  have h0 : index three (0 : three →₀ ℕ) = 1 := by simp [index]
  rw [h0] at h1
  fin_cases k <;> simp at h1

/-- **The paragraph "Three bases"** (`thin.tex`, after Remark 9.4) and the last sentence of
Remark 9.4 (4). Let `F(0) = 0` and `F(z) = z/(1 - z) + F(z^6) + F(z^10) + F(z^15)`. Then the symbol
of `F` over `{2, 3, 5}` is `1/(1 - X_2X_3 - X_2X_5 - X_3X_5)` at `z/(1 - z)`; its support is
`{6^i 10^j 15^l}`; `Λ` is the triangle with vertices `x(6)`, `x(10)`, `x(15)`; the traces at
`2`, `3`, `5` are `{x(15)}`, `{x(10)}`, `{x(6)}`; and no finite family of anchors satisfies the
hypotheses of Theorem 6.3. Uses: none. -/
theorem three_bases :
    let B := geo baseExponents
    let A := single B
    B * (1 - ∑ k, MvPowerSeries.monomial (baseExponents k) (1 : K)) = 1 ∧
    (∀ F : Series, PowerSeries.constantCoeff F = 0 →
      F = basisSeed (some Cons.labelOne) + (V 6 F + V 10 F + V 15 F) →
        F = action three_prime (A ())) ∧
    listSupport A = {s | ∃ i j l : ℕ, s = 6 ^ i * 10 ^ j * 15 ^ l} ∧
    limitingSupport A =
      convexHull ℝ {Fam.xvec three 6, Fam.xvec three 10, Fam.xvec three 15} ∧
    trace A 2 = {Fam.xvec three 15} ∧ trace A 3 = {Fam.xvec three 10} ∧
    trace A 5 = {Fam.xvec three 6} ∧
    ∀ (ι : Type) [Fintype ι] (b : ι → three → ℝ), (∀ i p, 0 ≤ b i p) →
      (∀ i, ∑ p, b i p ≤ 1) → (∀ x ∈ limitingSupport A, ∃ i, ∀ p, b i p ≤ x p) →
      ¬ ∑ i, (1 - ∑ p, b i p) < 1 := by
  intro B A
  have hs := three_prime
  have ix := base_index
  have t : ∀ p : three, trace A p = convexHull ℝ
      ((fun k => Fam.xvec three ((![6, 10, 15] : Fin 3 → ℕ) k)) ''
        {k | ¬ (p : ℕ) ∣ (![6, 10, 15] : Fin 3 → ℕ) k}) := by
    intro p
    have := geo_trace hs (some Cons.labelOne) base_ne p
    simp only [ix] at this
    exact this
  have t2 : trace A 2 = {Fam.xvec three 15} := by
    have : {k : Fin 3 | ¬ ((p2 : three) : ℕ) ∣ (![6, 10, 15] : Fin 3 → ℕ) k} = {2} := by
      ext k
      fin_cases k <;> simp
    have h := t p2
    rw [this, Set.image_singleton, convexHull_singleton] at h
    exact h
  have t3 : trace A 3 = {Fam.xvec three 10} := by
    have : {k : Fin 3 | ¬ ((p3 : three) : ℕ) ∣ (![6, 10, 15] : Fin 3 → ℕ) k} = {1} := by
      ext k
      fin_cases k <;> simp
    have h := t p3
    rw [this, Set.image_singleton, convexHull_singleton] at h
    exact h
  have t5 : trace A 5 = {Fam.xvec three 6} := by
    have : {k : Fin 3 | ¬ ((p5 : three) : ℕ) ∣ (![6, 10, 15] : Fin 3 → ℕ) k} = {0} := by
      ext k
      fin_cases k <;> simp
    have h := t p5
    rw [this, Set.image_singleton, convexHull_singleton] at h
    exact h
  have lim : limitingSupport A =
      convexHull ℝ {Fam.xvec three 6, Fam.xvec three 10, Fam.xvec three 15} := by
    have h := geo_limiting hs (some Cons.labelOne) base_ne
    simp only [ix] at h
    refine h.trans (congrArg _ ?_)
    ext y
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  refine ⟨geo_mul base_ne, fun F h0 hF => ?_, ?_, lim, t2, t3, t5, ?_⟩
  · refine action_geo hs (some Cons.labelOne) base_ne h0 ?_
    rw [Fin.sum_univ_three, ix, ix, ix]
    exact hF
  · refine (geo_list hs (some Cons.labelOne) base_ne).trans ?_
    ext s
    simp only [ix, Fin.prod_univ_three, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n 0, n 1, n 2, rfl⟩
    · rintro ⟨i, j, l, rfl⟩
      exact ⟨![i, j, l], rfl⟩
  · intro ι _ b pos le cover strict
    have mem : ∀ (p : ℕ) (x : three → ℝ) (hp : p ∈ three), trace A p = {x} →
        x ∈ limitingSupport A ∧ x ⟨p, hp⟩ = 0 := fun p x hp e => by
      have h : x ∈ trace A p := by
        rw [e]
        exact Set.mem_singleton x
      exact ⟨h.1, h.2 hp⟩
    have conn : IsPreconnected (limitingSupport A) := by
      rw [lim]
      exact (convex_convexHull ℝ _).isPreconnected
    have sum : ∀ x ∈ limitingSupport A, ∑ p, x p = 1 := fun x hx => by
      rw [limitingSupport_eq] at hx
      exact (Fam.limSupport_sub three hs (listSupport_smooth hs A) hx).2
    refine absurd (no_cover conn ⟨_, (mem 2 _ p2.2 t2).1⟩ sum (fun p => ?_) b pos le cover)
      (not_le.mpr strict)
    rcases three_cases p with rfl | rfl | rfl
    · exact ⟨_, mem 2 _ p2.2 t2⟩
    · exact ⟨_, mem 3 _ p3.2 t3⟩
    · exact ⟨_, mem 5 _ p5.2 t5⟩

end
end CandidateI.Trace.NoCover
