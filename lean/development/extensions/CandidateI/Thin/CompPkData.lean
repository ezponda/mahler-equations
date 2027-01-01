import CandidateI.Thin.CompRankPk

/-!
# The packet inputs of `thinrank_packets` from the pairwise form of Lemma `thinpack`

Article I-R9, Lemma `thinpack` and the proof of Lemma `thincomp` (`paper/thin.tex`). The conclusion
of `phases_packets_fam` is the pairwise form: for `j, j' ∈ 𝓔` and `n, n' ∈ 𝒯_L` with
`|(j+n) − (j'+n')| ≤ G`, the distance is `< D`, `q ∣ n − n'`, and `j + n = j' + n'` when both
sums are clean. Here `𝒫 = (𝓔 + 𝒯_L) ∩ [0,R)` (`pfSet`).

* `pf_props`: `hpack` and the pairwise form of (iii) for `𝒬^cl = 𝓔 + 𝒯_L^cl` (`hiii` of
  `thinrank_packets`).
* `hrep_of_supp`: the hypothesis `hrep` of `thinrank_packets` with `ω_i = rho` (`ζ_i^{ϱ(𝒞)}`),
  from `ζ_i^q = 1` and supports `n − j ∈ 𝒯_L` of the columns (printed: `n − j ∈ 𝒯_{2d}`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries

/-- `𝒫 = (𝓔 + 𝒯_L) ∩ [0,R)`. -/
noncomputable def pfSet (Ef : Finset ℕ) (A : Set ℕ) (L R : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range R).filter fun m => ∃ j ∈ Ef, ∃ n ∈ Sums A L, m = j + n

theorem mem_pfSet {Ef : Finset ℕ} {A : Set ℕ} {L R m : ℕ} :
    m ∈ pfSet Ef A L R ↔ m < R ∧ ∃ j ∈ Ef, ∃ n ∈ Sums A L, m = j + n := by
  classical
  unfold pfSet
  rw [Finset.mem_filter, Finset.mem_range]

theorem pf_props {Ef : Finset ℕ} {A Cl : Set ℕ} (hCl : Cl ⊆ A) {L R q : ℕ} {G D : ℝ}
    (h : ∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums A L, ∀ n' ∈ Sums A L,
      |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ G →
        |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < D ∧ (q : ℤ) ∣ (n : ℤ) - n' ∧
          (n ∈ Sums Cl L → n' ∈ Sums Cl L → j + n = j' + n')) :
    (∀ a ∈ pfSet Ef A L R, ∀ b ∈ pfSet Ef A L R, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D) ∧
    (∀ a ∈ pfSet Ef A L R, ∀ b ∈ pfSet Ef A L R,
      a ∈ {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n} →
      b ∈ {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n} → |(a : ℝ) - b| ≤ G → a = b) := by
  refine ⟨fun a ha b hb hab => ?_, fun a _ b _ haC hbC hab => ?_⟩
  · obtain ⟨_, j, hj, n, hn, rfl⟩ := mem_pfSet.mp ha
    obtain ⟨_, j', hj', n', hn', rfl⟩ := mem_pfSet.mp hb
    exact (h j hj j' hj' n hn n' hn' hab).1
  · obtain ⟨j, hj, n, hn, rfl⟩ := haC
    obtain ⟨j', hj', n', hn', rfl⟩ := hbC
    exact (h j hj j' hj' n (sums_mono hCl hn) n' (sums_mono hCl hn') hab).2.2 hn hn'

/-- The representations of a packet: `m ∈ 𝒯_L` with `j + m ∈ 𝒞` for some `j ∈ 𝓔`. -/
def Rep {ι : Type*} (C : ι → Finset ℕ) (Ef : Finset ℕ) (A : Set ℕ) (L : ℕ) (c : ι) (m : ℕ) :
    Prop :=
  ∃ j ∈ Ef, j + m ∈ C c ∧ m ∈ Sums A L

theorem hrep_of_supp {K : Type*} [Field K] (Pf Ef : Finset ℕ) {A : Set ℕ} {L R q : ℕ}
    {G D J0 : ℝ} (hG : 0 ≤ G) (hDG : 2 * D ≤ G)
    (hpack : ∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D)
    (hq : ∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums A L, ∀ n' ∈ Sums A L,
      |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ G → (q : ℤ) ∣ (n : ℤ) - n')
    (hq0 : 0 < q) {Γ : Type*} (j : Γ → ℕ) (hj : ∀ a, j a ∈ Ef) (Z : Γ → K⟦X⟧) (ζ : K)
    (hζ : ζ ^ q = 1) (hZ : ∀ a, SuppOn R (Sums A L) (Z a)) (hCR : ∀ c, ∀ n ∈ pk Pf G J0 c, n < R) :
    ∀ a c, ∀ n ∈ pk Pf G J0 c, PowerSeries.coeff n (X ^ j a * Z a) ≠ 0 →
      ζ ^ (n - j a) = rho (Rep (pk Pf G J0) Ef A L) ζ c := by
  obtain ⟨_, _, hdiam, _, _⟩ := pk_props Pf (J0 := J0) hG hDG hpack
  have hD : D ≤ G := by
    rcases le_or_gt 0 D with h | h <;> linarith
  intro a c n hn hcoef
  have hjn : j a ≤ n := by
    by_contra hjn
    apply hcoef
    rw [coeff_X_pow_mul']
    exact ite_eq_right_iff.mpr fun h' => absurd h' hjn
  have hcoef' : PowerSeries.coeff (n - j a) (Z a) ≠ 0 := by
    rw [coeff_X_pow_mul', ite_eq_left hjn] at hcoef
    exact hcoef
  have hmS : n - j a ∈ Sums A L := hZ a (n - j a) (by have := hCR c n hn; omega) hcoef'
  refine rho_spec (Rep (pk Pf G J0) Ef A L) hζ hq0 ?_ ⟨j a, hj a, by rwa [Nat.add_sub_cancel' hjn], hmS⟩
  rintro c m m' ⟨i1, hi1, hm, hmA⟩ ⟨i2, hi2, hm', hmA'⟩
  exact hq i1 hi1 i2 hi2 m hmA m' hmA' ((hdiam c (i2 + m') hm' (i1 + m) hm).le.trans hD)

end CandidateI.Thin.Comp
