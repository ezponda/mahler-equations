import CandidateI.Thin.CompIndep
import CandidateI.Thin.CompMonoWord

/-!
# Series-level pieces for the instantiation of Lemma `thincomp`

Article I, Section `thinplan` (paragraph on tails) and Lemma `thincomp` (`papers/I/thin.tex`).

* `suppOn_monoM`: a monomial in series with coefficients (below `R`) on `A` has its coefficients on
  the sums of `|s|` members of `A`.
* `rescale_eq_self`: if every nonzero coefficient of `y` has index divisible by `q` and `ζ^q = 1`,
  then `y(ζz) = y(z)` (printed: `y°(ζ_i z) = y°(z)`).
* `card_sym_option`: `|Sym (Option (Fin n)) d| = C(n+d, d)` (exponents of total degree `≤ d`).
* `diffSet`, `Dlam`, `Dlam_mem_words`: for `λ ∈ Sym (Option (Fin k' × Fin r)) d` the series
  `D_λ = ∏(F_{i+1,ρ} − F_{0,ρ})` over the pairs of `λ` lies in the span of the products of words of
  `k' + 1` operators `(i, μ)`, `|μ| ≤ d`: the input `hD` of `thincomp_iii_abstract`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries

variable {K : Type*} [Field K]

theorem suppOn_monoM {k r R : ℕ} {A : Set ℕ} (F : Fin k → Fin r → K⟦X⟧)
    (hF : ∀ i ρ, SuppOn R A (F i ρ)) (s : Multiset (Fin k × Fin r)) :
    SuppOn R (Sums A (Multiset.card s)) (monoM F s) := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa [monoM] using suppOn_one (K := K) R A 0
  | cons p s ih =>
    have h1 : monoM F (p ::ₘ s) = F p.1 p.2 * monoM F s := by
      unfold monoM
      rw [Multiset.map_cons, Multiset.prod_cons]
    rw [h1, Multiset.card_cons]
    refine suppOn_mono ?_ (suppOn_mul (hF p.1 p.2) ih)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [add_comm (Multiset.card s)]
    exact sums_add (sums_one ha) hb

theorem rescale_eq_self {y : K⟦X⟧} {ζ : K} {q : ℕ} (hζ : ζ ^ q = 1)
    (hy : ∀ n, PowerSeries.coeff n y ≠ 0 → q ∣ n) : rescale ζ y = y := by
  ext n
  rw [coeff_rescale]
  by_cases h : PowerSeries.coeff n y = 0
  · rw [h, mul_zero]
  · obtain ⟨m, rfl⟩ := hy n h
    rw [pow_mul, hζ, one_pow, one_mul]

theorem card_sym_option (n d : ℕ) :
    Fintype.card (Sym (Option (Fin n)) d) = (n + d).choose d := by
  rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_fin]
  congr 1
  omega

/-- The pairs `(i+1, ρ)` of the difference factors of `λ`. -/
def diffSet {k' r d : ℕ} (lm : Sym (Option (Fin k' × Fin r)) d) : Multiset (Fin (k' + 1) × Fin r) :=
  ((lm : Multiset (Option (Fin k' × Fin r))).filterMap id).map fun p => (p.1.succ, p.2)

theorem card_filterMap_le {α β : Type*} (f : α → Option β) (s : Multiset α) :
    Multiset.card (s.filterMap f) ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    cases h : f a with
    | none =>
      rw [Multiset.filterMap_cons_none a s h, Multiset.card_cons]
      omega
    | some b =>
      rw [Multiset.filterMap_cons_some f a s h, Multiset.card_cons, Multiset.card_cons]
      omega

theorem diffSet_card_le {k' r d : ℕ} (lm : Sym (Option (Fin k' × Fin r)) d) :
    Multiset.card (diffSet lm) ≤ d := by
  unfold diffSet
  rw [Multiset.card_map]
  exact (card_filterMap_le _ _).trans_eq lm.2

theorem diffSet_ne_zero {k' r d : ℕ} (lm : Sym (Option (Fin k' × Fin r)) d) :
    ∀ p ∈ diffSet lm, ((p.1 : Fin (k' + 1)) : ℕ) ≠ 0 := by
  intro p hp
  unfold diffSet at hp
  obtain ⟨p', _, rfl⟩ := Multiset.mem_map.mp hp
  simp

/-- `D_λ = ∏ (F_{i+1,ρ} − F_{0,ρ})` over the pairs of `λ`. -/
noncomputable def Dlam {k' r d : ℕ} (F : Fin (k' + 1) → Fin r → K⟦X⟧)
    (lm : Sym (Option (Fin k' × Fin r)) d) : K⟦X⟧ :=
  ((diffSet lm).map fun p => F p.1 p.2 - F ⟨0, Nat.succ_pos k'⟩ p.2).prod

theorem Dlam_mem_words {k' r d : ℕ} (F : Fin (k' + 1) → Fin r → K⟦X⟧)
    (lm : Sym (Option (Fin k' × Fin r)) d) :
    Dlam F lm ∈ Submodule.span K
      {y | ∃ w : List (Fin (k' + 1) × Expo r d), w.length = k' + 1 ∧ y = (w.map (Fop F)).prod} :=
  spanM_le_words F (diff_prod_mem (K := K) (Nat.succ_pos k') F (diffSet lm) (diffSet_ne_zero lm)
    (diffSet_card_le lm))

end CandidateI.Thin.Comp
