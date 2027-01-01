import CandidateI.Orbits.Divisors
import ArticleOne.I4BaseJetsR4

/-!
# Proposition 16.5 (`orbitcriterion`), independence: Euler derivatives

Let `F = F_B` have least common denominator `Δ` (`Δ(0) = 1`) and let `W ⊂ ℚ^S` be a subspace with
`E_Δ ⊄ W`. The family of all `(θ^k F)(z^{s(g)})`, `ν(g) ∈ W`, `k ≥ 0`, is algebraically
independent over `E(z)` for every field `E ⊇ K` (`euler_orbit`). The proof is the printed one:

* `(θ^k F)(z^{s(g)})` has the symbol `X^g B^{[k]}` (`action_orbitSymbol`);
* by Theorem 2.1 (a) (`I4Base.Operators.functions`) a dependence gives
  `∑_{k ≤ n} P_k B^{[k]} ∈ ⊕ A` with `supp P_k ⊆ W` and `P_n ≠ 0`, which `Divisors.top_zero`
  excludes (`symbols_independent`);
* an infinite family is independent when its finite subfamilies are.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto Finset MvPolynomial
open BetaI
open scoped Classical

namespace CandidateI.Orbits.Independence
noncomputable section

variable {S : Alphabet} {Λ : Labels}

/-- The symbol of `(θ^{k i} F_B)(z^{s(g i)})`. -/
def orbitSymbol (B : Λ → RowRing S) {I : Type} [Fintype I] (g : I → Expn S) (k : I → ℕ) (i : I)
    (J : transformedLabels Λ k) : RowRing S :=
  (PowerBasis.term (g i) : RowRing S) * transformedRows (fun _ : I => B) k i J

theorem action_orbitSymbol (hs : PrimeSet S) (B : Λ → RowRing S) {I : Type} [Fintype I]
    (g : I → Expn S) (k : I → ℕ) (i : I) :
    action hs (orbitSymbol B g k i) = ArticleI.V (index S (g i)) (euler (k i) (action hs B)) := by
  rw [actionEuler hs (fun _ : I => B) k i]
  exact Orbits.translate hs _ (g i)

theorem regular_orbitSymbol (B : Λ → RowRing S) (reg : ∀ j, RegularOperator S (B j)) {I : Type}
    [Fintype I] (g : I → Expn S) (k : I → ℕ) (i : I) (J : transformedLabels Λ k) :
    RegularOperator S (orbitSymbol B g k i J) := by
  obtain ⟨N, D, h, eq⟩ := transformedRows_regular (fun _ : I => B) (fun _ => reg) k i J
  refine ⟨PowerBasis.term (g i) * N, D, h, ?_⟩
  rw [orbitSymbol, mul_left_comm, eq, MvPolynomial.coe_mul]

theorem mul_mem_polynomialRows (Q : MvPolynomial S K) {R : RowRing S}
    (h : R ∈ polynomialRows S) : (Q : RowRing S) * R ∈ polynomialRows S := by
  obtain ⟨P, rfl⟩ := mem_polynomialRows.mp h
  exact mem_polynomialRows.mpr ⟨Q * P, MvPolynomial.coe_mul Q P⟩

/-- The terms of lower order: their denominators divide `∏_{k < n} τ^k Δ`. -/
theorem lower_mem (B : Λ → RowRing S) {Δ : MvPolynomial S K}
    (clear : ∀ j, (Δ : RowRing S) * B j ∈ polynomialRows S) {I : Type} [Fintype I]
    (g : I → Expn S) (k : I → ℕ) {n : ℕ} {i : I} (hi : k i < n) (J : transformedLabels Λ k) :
    ((∏ l ∈ range n, eulerPolynomial S l Δ : MvPolynomial S K) : RowRing S) *
      orbitSymbol B g k i J ∈ polynomialRows S := by
  rw [← Finset.mul_prod_erase (range n) (fun l => eulerPolynomial S l Δ) (Finset.mem_range.mpr hi),
    mul_comm (eulerPolynomial S (k i) Δ), MvPolynomial.coe_mul, orbitSymbol,
    mul_left_comm, mul_assoc]
  refine mul_mem_polynomialRows _ (mul_mem_polynomialRows _ ?_)
  unfold transformedRows
  split
  · rename_i h
    obtain ⟨w, hw⟩ := mem_polynomialRows.mp (clear h.choose)
    refine mem_polynomialRows.mpr ⟨eulerPolynomial S (k i) w, ?_⟩
    rw [← eulerPolynomial_coe, ← eulerPolynomial_coe, hw, map_mul]
  · rw [mul_zero]
    exact Submodule.zero_mem _

/-- The classes of the symbols `X^{g i} B^{[k i]}` are linearly independent when the pairs
`(g i, k i)` are distinct, `ν(g i) ∈ W` and `E_Δ ⊄ W`. -/
theorem symbols_independent (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → MvPolynomial S K)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    {Δ : MvPolynomial S K} (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ Δ ∣ C)
    (h0 : constantCoeff Δ ≠ 0) (W : Submodule ℚ (S → ℚ))
    (hW : ¬ ∀ a ∈ Δ.support, Width.vec a ∈ W) {I : Type} [Fintype I] (g : I → Expn S) (k : I → ℕ)
    (inj : Function.Injective fun i => (g i, k i)) (hg : ∀ i, Width.vec (g i) ∈ W) (c : I → K)
    (h : ∀ J, ∑ i, c i • orbitSymbol B g k i J ∈ polynomialRows S) : c = 0 := by
  by_contra hc
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  obtain ⟨m, hm, max⟩ := Finset.exists_max_image (univ.filter fun i => c i ≠ 0) k
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  have cm : c m ≠ 0 := (Finset.mem_filter.mp hm).2
  have clear (j : Λ) : (Δ : RowRing S) * B j ∈ polynomialRows S := by
    obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm Δ).mpr (dvd_refl Δ) j)
    exact mem_polynomialRows.mpr ⟨w, hw.symm⟩
  let P : MvPolynomial S K := ∑ i ∈ univ.filter (fun i => k i = k m), c i • PowerBasis.term (g i)
  have coeffP (a : Expn S) :
      P.coeff a = ∑ i ∈ univ.filter (fun i => k i = k m), if g i = a then c i else 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PowerBasis.term, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
    split <;> simp
  have Pm : P.coeff (g m) = c m := by
    rw [coeffP, Finset.sum_eq_single m]
    · simp
    · intro i hi hne
      have ki := (Finset.mem_filter.mp hi).2
      exact ite_eq_right fun e => hne (inj (Prod.ext e ki))
    · intro hn
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ m, (rfl : k m = k m)⟩) hn
  have supP : ∀ a ∈ P.support, Width.vec a ∈ W := by
    intro a ha
    rw [mem_support_iff, coeffP] at ha
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have e : g i = a := by
      by_contra n
      exact hi (ite_eq_right n)
    exact e ▸ hg i
  apply cm
  rw [← Pm]
  suffices P = 0 by rw [this]; rfl
  refine Divisors.top_zero hs den num red lcm h0 W hW (k m) supP fun j => ?_
  let Q : MvPolynomial S K := ∏ l ∈ range (k m), eulerPolynomial S l Δ
  let J := labelEmbedding Λ k m j
  have top (i : I) (hi : k i = k m) :
      orbitSymbol B g k i J = (PowerBasis.term (g i) : RowRing S) * eulerRow S (k m) (B j) := by
    have e : J = labelEmbedding Λ k i j := by
      apply Subtype.ext
      change eulerLabel (k m) j.val = eulerLabel (k i) j.val
      rw [hi]
    rw [orbitSymbol, e, transformedRows_at, hi]
  -- the sum over the top order, multiplied by `Q`, is a polynomial
  have whole := mul_mem_polynomialRows Q (h J)
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun i => k i = k m), mul_add] at whole
  have rest : (Q : RowRing S) *
      ∑ i ∈ univ.filter (fun i => ¬ k i = k m), c i • orbitSymbol B g k i J ∈
        polynomialRows S := by
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have ne := (Finset.mem_filter.mp hi).2
    rw [mul_smul_comm]
    by_cases ci : c i = 0
    · rw [ci, zero_smul]
      exact Submodule.zero_mem _
    · have le := max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ci⟩)
      exact Submodule.smul_mem _ _ (lower_mem B clear g k (lt_of_le_of_ne le ne) J)
  have main := (Submodule.add_mem_iff_left _ rest).mp whole
  have shape : ∑ i ∈ univ.filter (fun i => k i = k m), c i • orbitSymbol B g k i J =
      (P : RowRing S) * eulerRow S (k m) (B j) := by
    change _ = rowInclusion S P * _
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [top i (Finset.mem_filter.mp hi).2, map_smul, smul_mul_assoc]
    rfl
  rw [shape] at main
  obtain ⟨R, hR⟩ := mem_polynomialRows.mp main
  refine ⟨R, MvPolynomial.coe_injective S K ?_⟩
  have num_eq : (eulerPolynomial S (k m) (num j) : RowRing S) =
      (eulerPolynomial S (k m) (den j) : RowRing S) * eulerRow S (k m) (B j) := by
    rw [← eulerPolynomial_coe, ← eulerPolynomial_coe, ← eq j, map_mul]
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul, num_eq, hR]
  ring

/-- **Theorem 2.1 (a) for independent classes.** If no nontrivial combination of the symbols is a
vector of polynomials, the functions are algebraically independent over `E(z)`. -/
theorem independent_of_classes {Λ' : Labels} (hs : PrimeSet S) {I : Type} [Fintype I]
    (C : I → Λ' → RowRing S) (reg : ∀ i j, RegularOperator S (C i j))
    (h : ∀ c : I → K, (∀ J, ∑ i, c i • C i J ∈ polynomialRows S) → c = 0)
    (E : Type) [Field E] [Algebra K E] :
    letI : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
      CoeffExtension.rationalLaurent.toAlgebra
    AlgebraicIndependent (FractionRing (Polynomial E))
      (fun i => (Functional.formalMap (action hs (C i)) : LaurentSeries E)) := by
  let _ : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
    CoeffExtension.rationalLaurent.toAlgebra
  obtain ⟨b, hb⟩ := Operators.functions hs C reg
  obtain ⟨_, ideal⟩ := hb E
  rw [algebraicIndependent_iff_ker_eq_bot]
  refine ideal.trans ?_
  rw [Ideal.span_eq_bot]
  rintro P ⟨c, hc, rfl⟩
  simp [h c hc]

/-- **Independence of the Euler derivatives along an orbit.** `G` is a set of exponent vectors
contained in `W`, and `E_Δ ⊄ W`. -/
theorem euler_orbit (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → MvPolynomial S K)
    (eq : ∀ j, (den j : RowRing S) * B j = num j) (red : ∀ j, IsRelPrime (den j) (num j))
    {Δ : MvPolynomial S K} (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ Δ ∣ C)
    (unit : constantCoeff Δ = 1) (W : Submodule ℚ (S → ℚ))
    (hW : ¬ ∀ a ∈ Δ.support, Width.vec a ∈ W) (G : Set (Expn S))
    (hG : ∀ g ∈ G, Width.vec g ∈ W) (E : Type) [Field E] [Algebra K E] :
    letI : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
      CoeffExtension.rationalLaurent.toAlgebra
    AlgebraicIndependent (FractionRing (Polynomial E)) (fun u : G × ℕ =>
      (Functional.formalMap (ArticleI.V (index S u.1.val) (euler u.2 (action hs B))) :
        LaurentSeries E)) := by
  let _ : Algebra (FractionRing (Polynomial E)) (LaurentSeries E) :=
    CoeffExtension.rationalLaurent.toAlgebra
  have reg (j : Λ) : RegularOperator S (B j) := by
    obtain ⟨w, hw⟩ := Symbols.clear_of_dvd (eq j) ((lcm Δ).mpr (dvd_refl Δ) j)
    exact ⟨w, Δ, unit, hw⟩
  refine algebraicIndependent_of_finite_type fun t ht => ?_
  let _ : Fintype t := ht.fintype
  let g : t → Expn S := fun i => i.val.1.val
  let k : t → ℕ := fun i => i.val.2
  have inj : Function.Injective fun i => (g i, k i) := by
    intro i j e
    have e₁ : g i = g j := (Prod.mk.inj e).1
    have e₂ : k i = k j := (Prod.mk.inj e).2
    exact Subtype.ext (Prod.ext (Subtype.ext e₁) e₂)
  have ind := independent_of_classes hs (orbitSymbol B g k) (regular_orbitSymbol B reg g k)
    (symbols_independent hs B den num eq red lcm (by rw [unit]; exact one_ne_zero) W hW g k inj
      fun i => hG _ i.val.1.property) E
  simp only [action_orbitSymbol] at ind
  exact ind

end
end CandidateI.Orbits.Independence
