import CandidateI.Thin.FamDiv
import CandidateI.Thin.FinalStatement
import CandidateI.Thin.FinalBasis

/-!
# Lemma 9.6 with the printed choice of the numbers `τ_j`

Article I, `thin.tex`, Lemma `thinfam` (Families of regions). In print the numbers are chosen
recursively: `0 < τ_1 < c`; `ν_j, κ_j ∈ (0, τ_j/(4m)]`; and `τ_{j+1}` is `τ_j/2` if the compact set
`Λ ∖ O_j` is empty, and otherwise half the smaller of `τ_j` and the minimum of `x_p` on it.

`PrintedChoice` states this choice word for word, `exists_least` shows that the minimum exists,
`printedChoice_exists` that the recursion can be carried out for every `τ_1 < c` and every rule
for `ν_j, κ_j`, and `famChoice_of_printed` that a printed choice has the properties
(`Fam.FamChoice`) used in the proof. `families` is the printed lemma; `families_of_list` is the
same statement for the limiting support of a list of symbols.
Indices: the printed `j = 1, …, N` is `j = 0, …, N - 1` here, and `m = g + 1`.
No external input is used.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript
open Filter CandidateI.Thin CandidateI.Thin.Fam

namespace CandidateI.Trace.PrintedFamilies
noncomputable section

variable (S : Finset ℕ)

/-- `Λ ∖ O_j`: the part of the limiting support outside the family with numbers `ν`, `τ`. -/
def outside (T : Set ℕ) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (ν τ : ℝ) : Set (S → ℝ) :=
  limSupport S T \ regions S pS xt ν τ

/-- **The printed recursive choice.** -/
structure PrintedChoice (T : Set ℕ) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (c : ℝ) (N : ℕ)
    (τ ν κ : ℕ → ℝ) : Prop where
  first_pos : 0 < τ 0
  first_lt : τ 0 < c
  nu_pos : ∀ j < N, 0 < ν j
  nu_le : ∀ j < N, ν j ≤ τ j / (4 * ((g : ℝ) + 1))
  kappa_pos : ∀ j < N, 0 < κ j
  kappa_le : ∀ j < N, κ j ≤ τ j / (4 * ((g : ℝ) + 1))
  next_empty : ∀ j < N, outside S T pS xt (ν j) (τ j) = ∅ → τ (j + 1) = τ j / 2
  next_min : ∀ j < N, ∀ μ : ℝ,
    IsLeast ((fun y : S → ℝ => y pS) '' outside S T pS xt (ν j) (τ j)) μ →
      τ (j + 1) = min (τ j) μ / 2

variable (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T) (pS : S) {g : ℕ}
  (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)

include hS hT in
/-- If `Λ ∖ O_j` is not empty, `x_p` has a minimum on it. -/
theorem exists_least {ν τ : ℝ} (ne : (outside S T pS xt ν τ).Nonempty) :
    ∃ μ, IsLeast ((fun y : S → ℝ => y pS) '' outside S T pS xt ν τ) μ :=
  ((fam_compact S hS hT pS xt ν τ).image (continuous_apply pS)).exists_isLeast (ne.image _)

include hS hT htr in
/-- One step of the recursion: the printed `τ_{j+1}` is positive, smaller than `τ_j` and smaller
than `x_p` on `Λ ∖ O_j`. -/
theorem step {ν τ τ' : ℝ} (hν : 0 < ν) (hτ : 0 < τ)
    (empty : outside S T pS xt ν τ = ∅ → τ' = τ / 2)
    (least : ∀ μ : ℝ, IsLeast ((fun y : S → ℝ => y pS) '' outside S T pS xt ν τ) μ →
      τ' = min τ μ / 2) :
    0 < τ' ∧ τ' < τ ∧ ∀ y ∈ outside S T pS xt ν τ, τ' < y pS := by
  rcases Set.eq_empty_or_nonempty (outside S T pS xt ν τ) with h | h
  · rw [empty h]
    refine ⟨by linarith, by linarith, fun y hy => ?_⟩
    rw [h] at hy
    exact absurd hy (Set.notMem_empty y)
  · obtain ⟨μ, hμ⟩ := exists_least S hS hT pS xt h
    have hμ0 : 0 < μ := by
      obtain ⟨y, hy, rfl⟩ := hμ.1
      exact lt_of_le_of_ne ((limSupport_sub S hS hT hy.1).1 pS)
        (Ne.symm (fam_disjoint S hS hT pS xt htr τ hν y hy))
    rw [least μ hμ]
    have h1 := min_le_left τ μ
    have h2 := min_le_right τ μ
    have h3 : 0 < min τ μ := lt_min hτ hμ0
    refine ⟨by linarith, by linarith, fun y hy => ?_⟩
    have h4 : μ ≤ y pS := hμ.2 ⟨y, hy, rfl⟩
    linarith

include hS hT htr in
/-- **The printed choice has the properties used in the proof of Lemma 9.6.** -/
theorem famChoice_of_printed {c : ℝ} {N : ℕ} {τ ν κ : ℕ → ℝ}
    (h : PrintedChoice S T pS xt c N τ ν κ) : FamChoice S T pS xt c N τ ν κ := by
  have pos : ∀ j ≤ N, 0 < τ j := by
    intro j
    induction j with
    | zero => exact fun _ => h.first_pos
    | succ j ih =>
      intro hj
      exact (step S hS hT pS xt htr (h.nu_pos j hj) (ih (Nat.le_of_succ_le hj))
        (h.next_empty j hj) (h.next_min j hj)).1
  have st := fun j (hj : j < N) => step S hS hT pS xt htr (h.nu_pos j hj) (pos j hj.le)
    (h.next_empty j hj) (h.next_min j hj)
  exact ⟨h.first_pos, h.first_lt, h.nu_pos, h.nu_le, h.kappa_pos, h.kappa_le,
    fun j hj => (st j hj).1, fun j hj => (st j hj).2.1, fun j hj => (st j hj).2.2⟩

include hS hT htr in
/-- **The printed choices can be made**, for every `τ_1 ∈ (0, c)` and every rule `n`, `k` giving
`ν_j, κ_j ∈ (0, τ_j/(4m)]` from `τ_j`. -/
theorem printedChoice_exists {c τ₁ : ℝ} (h0 : 0 < τ₁) (h1 : τ₁ < c) (n k : ℝ → ℝ)
    (hn : ∀ t, 0 < t → 0 < n t ∧ n t ≤ t / (4 * ((g : ℝ) + 1)))
    (hk : ∀ t, 0 < t → 0 < k t ∧ k t ≤ t / (4 * ((g : ℝ) + 1))) (N : ℕ) :
    ∃ τ ν κ : ℕ → ℝ, τ 0 = τ₁ ∧ (∀ j, ν j = n (τ j)) ∧ (∀ j, κ j = k (τ j)) ∧
      PrintedChoice S T pS xt c N τ ν κ := by
  classical
  let f : ℝ → ℝ := fun t =>
    if h : ∃ μ, IsLeast ((fun y : S → ℝ => y pS) '' outside S T pS xt (n t) t) μ then
      min t (Classical.choose h) / 2 else t / 2
  let τ : ℕ → ℝ := fun j => Nat.rec τ₁ (fun _ t => f t) j
  have next : ∀ j, τ (j + 1) = f (τ j) := fun _ => rfl
  have fempty : ∀ t, outside S T pS xt (n t) t = ∅ → f t = t / 2 := by
    intro t h
    have no : ¬ ∃ μ, IsLeast ((fun y : S → ℝ => y pS) '' outside S T pS xt (n t) t) μ := by
      rintro ⟨μ, hμ, -⟩
      rw [h, Set.image_empty] at hμ
      exact hμ
    exact dite_eq_right no
  have fleast : ∀ t μ, IsLeast ((fun y : S → ℝ => y pS) '' outside S T pS xt (n t) t) μ →
      f t = min t μ / 2 := by
    intro t μ hμ
    have yes : ∃ μ, IsLeast ((fun y : S → ℝ => y pS) '' outside S T pS xt (n t) t) μ := ⟨μ, hμ⟩
    have e : f t = min t (Classical.choose yes) / 2 := dite_eq_left yes
    rw [e, (Classical.choose_spec yes).unique hμ]
  have pos : ∀ j, 0 < τ j := by
    intro j
    induction j with
    | zero => exact h0
    | succ j ih =>
      rw [next]
      exact (step S hS hT pS xt htr (hn _ ih).1 ih (fempty _) (fleast _)).1
  exact ⟨τ, fun j => n (τ j), fun j => k (τ j), rfl, fun _ => rfl, fun _ => rfl,
    ⟨h0, h1, fun j _ => (hn _ (pos j)).1, fun j _ => (hn _ (pos j)).2,
      fun j _ => (hk _ (pos j)).1, fun j _ => (hk _ (pos j)).2,
      fun j _ h => (next j).trans (fempty _ h),
      fun j _ μ hμ => (next j).trans (fleast _ μ hμ)⟩⟩

include hS hT htr in
/-- **Lemma 9.6 of Article I (families of regions)**, for the printed choice. `T` is the union
`𝒮` of the supports, `Λ` its limiting support, `Λ_p` its trace at `p ∈ S`, equal to the finite
set `{x^{(1)}, …, x^{(g)}}`. For every `j`: `Λ ∖ O_j` is compact and disjoint from `{x_p = 0}`;
(i) the margin `Δ_j = 1 - ∑_i (1 - β_{j,i})` is at least `τ_j/2`, `β_{j,m} ≥ τ_j/2`,
`β_{j,i} ≥ Δ_j` and `β_{j,l} ≥ 1 - ν_j - κ_j`; (ii) every point of `Λ` lies in `O_j` for all `j`
except at most one, and for all `j` if `x_p = 0` or `x_p ≥ c`; (iii) for all large `H`, every
`s ∈ 𝒮` with `B ≤ s ≤ 2JH` is divisible by some `D_{j,i}` for all `j` except at most one, and for
all `j` if `p^{ν_p(s)} ≤ q` or `ν_p(s) log p ≥ c log H`.
Difference: none (`c ≤ 1/2` as in the definition of `c`; `q` and `J > 0` arbitrary). -/
theorem families {c : ℝ} (hc : c ≤ 1 / 2) {N : ℕ} {τ ν κ : ℕ → ℝ}
    (h : PrintedChoice S T pS xt c N τ ν κ) (q : ℕ) {J : ℝ} (hJ : 0 < J) :
    (∀ j < N, IsCompact (outside S T pS xt (ν j) (τ j)) ∧
      ∀ y ∈ outside S T pS xt (ν j) (τ j), y pS ≠ 0) ∧
    (∀ j < N, τ j / 2 ≤ 1 - ∑ i, (1 - beta S pS xt (ν j) (τ j) (κ j) i) ∧
      τ j / 2 ≤ beta S pS xt (ν j) (τ j) (κ j) (Fin.last g) ∧
      (∀ i, 1 - ∑ i', (1 - beta S pS xt (ν j) (τ j) (κ j) i') ≤
        beta S pS xt (ν j) (τ j) (κ j) i) ∧
      ∀ l : Fin g, 1 - ν j - κ j ≤ beta S pS xt (ν j) (τ j) (κ j) (Fin.castSucc l)) ∧
    (∀ y ∈ limSupport S T,
      (∀ j < N, ∀ j' < N, y ∉ regions S pS xt (ν j) (τ j) →
        y ∉ regions S pS xt (ν j') (τ j') → j = j') ∧
      (y pS = 0 ∨ c ≤ y pS → ∀ j < N, y ∈ regions S pS xt (ν j) (τ j))) ∧
    ∀ᶠ H : ℝ in atTop, ∀ s ∈ T, Bscale S H ≤ s → (s : ℝ) ≤ 2 * J * H →
      ((Finset.range N).filter (fun j =>
          ¬ ∃ i, Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H) ∣ s)).card ≤ 1 ∧
      (((pS : ℕ) ^ s.factorization pS ≤ q ∨
          c * Real.log H ≤ (s.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ)) →
        ∀ j < N, ∃ i, Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log H) ∣ s) := by
  have hF := famChoice_of_printed S hS hT pS xt htr h
  exact ⟨fun j hj => ⟨fam_compact S hS hT pS xt _ _,
      fam_disjoint S hS hT pS xt htr _ (hF.ν_pos j hj)⟩,
    fun j hj => fam_i S hS hT pS xt htr hc hF hj,
    fun y hy => ⟨fun j hj j' hj' h1 h2 => fam_ii S hS hT pS xt hF hy hj hj' h1 h2,
      fun hp j hj => fam_ii_all S hS hT pS xt htr hF hy hp hj⟩,
    fam_iii S hS hT pS xt htr hc hF q hJ⟩

/-- The setting of the lemma for a list of symbols with finite trace at `p ∈ S`: the trace is
the set of the points `x^{(1)}, …, x^{(g)}` for some enumeration without repetitions, and it is
the set `{x ∈ Λ : x_p = 0}` of `families`, with `𝒮` the support of the list. -/
theorem families_of_list {S : Alphabet} (hs : PrimeSet S) {L : Labels} {I : Type}
    (A : I → L → RowRing S) {p : ℕ} (hp : p ∈ S)
    (fin : (Final.trace A p).Finite) :
    ∃ (g : ℕ) (xt : Fin g → S → ℝ), Function.Injective xt ∧ g = (Final.trace A p).ncard ∧
      Set.range xt = Final.trace A p ∧
      Smooth S (Final.listSupport A) ∧
      limSupport S (Final.listSupport A) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt := by
  classical
  have e := fin.toFinset.equivFin
  have hr : Set.range (fun i => ((e.symm i : fin.toFinset) : S → ℝ)) = Final.trace A p := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact fin.mem_toFinset.mp (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, fin.mem_toFinset.mpr hy⟩, by simp⟩
  refine ⟨fin.toFinset.card, fun i => ((e.symm i : fin.toFinset) : S → ℝ), ?_, ?_, hr, ?_, ?_⟩
  · intro i i' h
    exact e.symm.injective (Subtype.ext h)
  · rw [Set.ncard_eq_toFinset_card _ fin]
  · exact Final.listSupport_smooth hs A
  · rw [hr, ← Final.limitingSupport_eq]
    ext y
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 hp⟩⟩

end
end CandidateI.Trace.PrintedFamilies
