import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.PlaceCompositions
import CandidateI.Thin.ConsMain

/-!
# Corollary 16.2 (`firstpowers`): the first `N` powers

Article I, Section 16 (`grids.tex`). Let `D = max_{e ∈ E_Δ} s(e)`, `N ≥ 1`. In each case of
Proposition 16.1 the values `F_B(α^n)`, `1 ≤ n ≤ N`, have transcendence degree `N - ⌊N/D⌋` over `K`; those
with `D ∤ n` form a transcendence basis; the equations
`∑_{e ∈ E_Δ} δ_e F_B(α^{n s(e)}) = R_Δ(α^n)`, `1 ≤ n ≤ N/D`, generate the ideal of relations. The same
holds for the functions `F_B(z^n)` over `ℂ(z)`.

This file assembles the statement for values from the specialization of the dilates, for an alphabet `S` that
contains the primes up to `N`; this is the first step of the printed proof (enlarging `S` changes neither `B`
nor `Δ`). `R_Δ = Δ(V) F_B`. The statement for every `S`, with the convergence of the series and the case (PS),
is in `CandidateI.Printed.FirstPowersPrinted`; the derivatives through order `J` are in
`CandidateI.Printed.JetsPrinted`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto I4Contacto.Angles Finset
open BetaI MvPolynomial CandidateI.Powers CandidateI.PowersCases
open scoped Classical

noncomputable section
namespace CandidateI.Printed.FirstPowers

variable {S : Alphabet} {Λ : Labels}

/-- `V_m (P(V) F) = ∑_e P_e V_{m s(e)} F`. -/
theorem dilate_operator (hs : PrimeSet S) (P : MvPolynomial S K) (g : Series) {m : ℕ} (hm : 0 < m) :
    V m (applyOp S P g) = ∑ e ∈ P.support, P.coeff e • V (m * index S e) g := by
  rw [applyOp, Vexpand hm.ne', map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, ← Vexpand hm.ne', Vcompose hm.ne' (indexPos hs e).ne']

/-- The combination of the dilates given by the row at `m`. -/
theorem row_series (hs : PrimeSet S) (P : MvPolynomial S K) (g : Series) {a : Expn S}
    (pa : ∀ i ∈ P.support, index S i ≤ index S a) {N m : ℕ} (hm : m ∈ Icc 1 (N / index S a)) :
    ∑ n : ↥(Icc 1 N), rowCoeff P N m n • V n.val g = V m (applyOp S P g) := by
  obtain ⟨m1, mN⟩ := mem_Icc.mp hm
  rw [dilate_operator hs P g m1]
  simp only [rowCoeff, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have mem : m * index S e ∈ Icc 1 N := by
    refine mem_Icc.mpr ⟨Nat.mul_pos m1 (indexPos hs e), ?_⟩
    exact (Nat.mul_le_mul mN (pa e he)).trans (Nat.div_mul_le_self N _)
  rw [Finset.sum_eq_single (⟨m * index S e, mem⟩ : ↥(Icc 1 N))]
  · rw [ite_eq_left rfl]
  · intro n _ hn
    rw [ite_eq_right fun h => hn (Subtype.ext h.symm)]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The sum of the row at `m` over the labels `n ≤ N`. -/
theorem row_sum (hs : PrimeSet S) (P : MvPolynomial S K) {F : Type} [NormedField F] (φ : K →+* F)
    (y : ℕ → F) {a : Expn S} (pa : ∀ i ∈ P.support, index S i ≤ index S a) {N m : ℕ}
    (hm : m ∈ Icc 1 (N / index S a)) :
    ∑ n : ↥(Icc 1 N), φ (rowCoeff P N m n) * y n.val =
      ∑ e ∈ P.support, φ (P.coeff e) * y (m * index S e) := by
  obtain ⟨m1, mN⟩ := mem_Icc.mp hm
  simp only [rowCoeff, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  have mem : m * index S e ∈ Icc 1 N := by
    refine mem_Icc.mpr ⟨Nat.mul_pos m1 (indexPos hs e), ?_⟩
    exact (Nat.mul_le_mul mN (pa e he)).trans (Nat.div_mul_le_self N _)
  rw [Finset.sum_eq_single (⟨m * index S e, mem⟩ : ↥(Icc 1 N))]
  · rw [ite_eq_left rfl]
  · intro n _ hn
    rw [ite_eq_right fun h => hn (Subtype.ext h.symm), map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem coe_expand (m : ℕ) (hm : 0 < m) (Q : Polynomial K) :
    ((Polynomial.expand K m Q : Polynomial K) : Series) = V m (Q : Series) := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_expand hm, V, PowerSeries.coeff_mk]
  split_ifs
  · rw [Polynomial.coeff_coe]
  · rfl

/-- If `R` is regular at `α^m` with value `k`, then `R(z^m)` is regular at `α` with value `k`. -/
theorem regular_dilate {R : Series} {α k : K} {m : ℕ} (hm : 0 < m)
    (h : RegularValue R (α ^ m) k) : RegularValue (V m R) α k := by
  obtain ⟨N, D, ⟨D0, rep⟩, hD, hN⟩ := h
  refine ⟨Polynomial.expand K m N, Polynomial.expand K m D,
    ⟨by rw [Polynomial.expand_eval, zero_pow hm.ne']; exact D0, ?_⟩, ?_, ?_⟩
  · rw [coe_expand m hm, coe_expand m hm, ← rep, Vexpand hm.ne', Vexpand hm.ne', Vexpand hm.ne',
      map_mul]
  · rw [Polynomial.expand_eval]
    exact hD
  · rw [Polynomial.expand_eval, Polynomial.expand_eval]
    exact hN

set_option synthInstance.maxHeartbeats 200000 in
/-- Conclusion of Corollary 16.2 for the values `F(α^n)`, `n ≤ N`, at the embedding `φ`, with `Δ = P` and
`R_Δ = P(V) F`. In the rows, `k m` is the value at `α^m` of the rational function `R_Δ`, that is
`∑_{e ∈ E_Δ} δ_e F(α^{m s(e)}) = R_Δ(α^m)`. -/
def ValueConclusion {F : Type} [NormedField F] (φ : K →+* F) (α : K) (g : Series)
    (P : MvPolynomial S K) (D N : ℕ) : Prop :=
  letI := φ.toAlgebra
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun n : ↥(Icc 1 N) => powVal φ α g n.val)) =
      ((N - N / D : ℕ) : Cardinal) ∧
    AlgebraicIndependent K (fun n : ↥(BetaI.FirstPowers.kept N D) => powVal φ α g n.val) ∧
    IsTranscendenceBasis K (fun n : ↥(BetaI.FirstPowers.kept N D) =>
      (⟨powVal φ α g n.val, IntermediateField.subset_adjoin K _
        ⟨⟨n.val, (Finset.mem_sdiff.mp n.2).1⟩, rfl⟩⟩ :
        IntermediateField.adjoin K (Set.range fun n : ↥(Icc 1 N) => powVal φ α g n.val))) ∧
    ∃ k : ℕ → K,
      (∀ m ∈ Icc 1 (N / D), RegularValue (applyOp S P g) (α ^ m) (k m) ∧
        ∑ e ∈ P.support, φ (P.coeff e) * powVal φ α g (m * index S e) = φ (k m)) ∧
      RingHom.ker (aeval (fun n : ↥(Icc 1 N) => powVal φ α g n.val) :
          MvPolynomial ↥(Icc 1 N) K →ₐ[K] F).toRingHom =
        Ideal.span {p | ∃ m ∈ Icc 1 (N / D), p = row P N m (k m)}

/-- The labels in the basis are the `n ≤ N` not divisible by `D`. -/
theorem kept_iff {N D : ℕ} (hD : 0 < D) (n : ℕ) :
    n ∈ BetaI.FirstPowers.kept N D ↔ 1 ≤ n ∧ n ≤ N ∧ ¬D ∣ n :=
  BetaI.FirstPowers.mem_kept hD

theorem values_of_specialization {F : Type} [NormedField F] (hs : PrimeSet S) (B : Λ → RowRing S)
    (den num : Λ → MvPolynomial S K) (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j)) (P : MvPolynomial S K)
    (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ P ∣ C) (unit : constantCoeff P = 1)
    (a : Expn S) (ha : a ∈ P.support) (pa : ∀ i ∈ P.support, index S i ≤ index S a) (N : ℕ)
    (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S) (φ : K →+* F) {α : K} (lt : ‖φ α‖ < 1)
    (spec : ∀ T ⊆ Icc 1 N, DilatesSpecialize φ α (action hs B) T) :
    ValueConclusion φ α (action hs B) P (index S a) N := by
  let _ := φ.toAlgebra
  obtain ⟨ai, basis⟩ := basis_of hs B den num eq red P lcm unit a ha pa N sub φ α spec
  obtain ⟨k, hk⟩ := ideal_of hs B den num eq red P lcm unit a ha pa N sub φ lt (spec _ subset_rfl)
  refine ⟨degree_of hs B den num eq red P lcm unit a ha pa N sub φ α (spec _ subset_rfl), ai, basis,
    k, fun m hm => ?_, hk⟩
  have m1 := (mem_Icc.mp hm).1
  let g := action hs B
  let y : ↥(Icc 1 N) → F := fun n => powVal φ α g n.val
  have relation {c : ↥(Icc 1 N) → K} {r : K}
      (h : affine c r ∈ RingHom.ker (aeval y : MvPolynomial ↥(Icc 1 N) K →ₐ[K] F).toRingHom) :
      ∑ n, φ (c n) * y n = φ r := by
    have h' : aeval y (affine c r) = 0 := h
    simp only [affine, map_sub, map_sum, map_mul, aeval_C, aeval_X] at h'
    exact sub_eq_zero.mp h'
  have hrow : ∑ e ∈ P.support, φ (P.coeff e) * powVal φ α g (m * index S e) = φ (k m) := by
    rw [← row_sum hs P φ (powVal φ α g) pa hm]
    refine relation ?_
    rw [hk]
    exact Ideal.subset_span ⟨m, hm, rfl⟩
  refine ⟨?_, hrow⟩
  choose w hw using fun j => Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
  have allowed : AllowedRHS (applyOp S P g) := by
    rw [action_clear hs B P w hw]
    exact expressionAllowed hs w
  have nt : ∀ l : ℕ, 0 < l → (α ^ m) ^ l ≠ 1 := fun l hl h =>
    not_torsion φ lt (m * l) (Nat.mul_pos m1 hl) (by rw [pow_mul]; exact h)
  obtain ⟨k', hk'⟩ := regular_of_allowed allowed nt
  have vals : values51 φ α (fun n : ↥(Icc 1 N) => V n.val g) = y := by
    funext n
    exact PowerBasis.powerValue φ α g n.val (mem_Icc.mp n.2).1
  have ker := (spec _ subset_rfl).2
  rw [vals] at ker
  have h2 : ∑ n, φ (rowCoeff P N m n) * y n = φ k' := by
    refine relation ?_
    refine ker.symm ▸ Ideal.subset_span ⟨rowCoeff P N m, k', ?_, rfl⟩
    rw [row_series hs P g pa hm]
    exact regular_dilate m1 hk'
  have : k m = k' := φ.injective (hrow.symm.trans
    ((row_sum hs P φ (powVal φ α g) pa hm).symm.trans h2))
  rw [this]
  exact hk'

section Values

variable {E : Type} [Field E] [NumberField E] (hs : PrimeSet S) (B : Λ → RowRing S)
  (den num : Λ → MvPolynomial S K) (eq : ∀ j, (den j : RowRing S) * B j = num j)
  (red : ∀ j, IsRelPrime (den j) (num j)) (P : MvPolynomial S K)
  (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ P ∣ C) (unit : constantCoeff P = 1)
  (a : Expn S) (ha : a ∈ P.support) (pa : ∀ i ∈ P.support, index S i ≤ index S a) (N : ℕ)
  (sub : ∀ n ∈ Icc 1 N, n.primeFactors ⊆ S) (v : I4Descenso.Place E)
  (φ : K →+* I4Descenso.evaluationField v) {α : K}

include eq red lcm unit ha pa sub

/-- **Corollary 16.2, values, first case**: `E_Δ` spans at most two dimensions. Every contracting place of
every nonzero algebraic `α`. Uses: none. -/
theorem first_powers_two_directions (hd : Bridge.dim P.support ≤ 2) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    ValueConclusion φ α (action hs B) P (index S a) N :=
  values_of_specialization hs B den num eq red P lcm unit a ha pa N sub φ lt fun _ hT =>
    spec_twoDirections hs B den num eq P lcm unit hd v φ nz lt
      (fun _ hn => (mem_Icc.mp (hT hn)).1) fun n hn => sub n (hT hn)

/-- **Corollary 16.2, values, second case**: only the `ι`-entry of `B` is nonzero. Uses: input (b), through
Theorem A(3). -/
theorem first_powers_iota [ExternalInput.Logarithms] (iota : ∀ j : Λ, j.val ≠ none → B j = 0) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    ValueConclusion φ α (action hs B) P (index S a) N :=
  values_of_specialization hs B den num eq red P lcm unit a ha pa N sub φ lt fun _ hT =>
    PlaceCompositions.spec_iota Port103.realQ hs B P (by rintro rfl; simp at unit)
      (fun j => Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)) iota v φ nz lt
      (fun _ hn => (mem_Icc.mp (hT hn)).1) fun n hn => sub n (hT hn)

/-- **Corollary 16.2, values, third case**: `B` satisfies the hypothesis of Theorem 9.2, that is, the trace
of its support at some prime `p` is finite. -/
theorem first_powers_thin {p : ℕ} (hp : p.Prime)
    (fin : (Thin.Final.trace (fun _ : Unit => B) p).Finite) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    ValueConclusion φ α (action hs B) P (index S a) N :=
  values_of_specialization hs B den num eq red P lcm unit a ha pa N sub φ lt
    (Thin.Cons.thinDilates_of_thin Thin.Final.thin_ac_proved hs B (fun j => by
      obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm P).mpr (dvd_refl P) j)
      exact ⟨w, P, unit, hw⟩) hp fin N sub v φ nz lt)

end Values

end CandidateI.Printed.FirstPowers
