import CandidateI.Powers
import CandidateI.Forms

/-!
# Proposition `orbitcriterion`: the relation among translates

Let `F = F_B` have least common denominator `Δ` (`Δ(0) = 1`) and let `𝓜` be a
multiplicative submonoid of `M_S`. The monoid is given here by its exponent
vectors `G = ν(𝓜)`, an additive submonoid of `ℕ^S` (`index` is an isomorphism
of monoids `ℕ^S ≅ M_S`, so the two descriptions are the same), and
`F(z^m) = V_m F` with `m = s(g)`.

* `orbit_relation`: if `E_Δ ⊆ W = span_ℚ ν(𝓜)`, there is a nontrivial finite
  relation `∑ c_g F(z^{s(g)}) ∈ K(z)`, `g ∈ G` (first assertion of the
  proposition). Route of the printed proof: each `X^a`, `a ∈ E_Δ`, is algebraic
  over `A_𝓜 = K[X^g : g ∈ G]` (`int_relation`, `monomial_isAlgebraic`), hence
  so is `Δ`; an annihilating polynomial of least degree has nonzero constant
  term `R₀ ∈ A_𝓜` and `Δ ∣ R₀` (`exists_multiple`); the kernel criterion
  (`CandidateI.Powers.rational_iff`) turns `R₀` into the relation.
* `orbit_iff`: with the converse (`CandidateI.Forms.support_le_of_dvd`), a
  nontrivial finite relation among the translates exists iff `E_Δ ⊆ W`.

Not covered: the second assertion (algebraic independence of
`(θ^k F)(z^m)` over `ℂ(z)` when `E_Δ ⊄ W`), which needs Theorem `main`(a)
for the symbols `B^{[k]}` of the Euler derivatives.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto Finset MvPolynomial
open BetaI
open scoped Classical

namespace CandidateI.Orbits
noncomputable section

variable {S : Alphabet} {Λ : Labels}

/-- The monomials `X^g`, `g ∈ G`. -/
def monos (G : AddSubmonoid (Expn S)) : Set (MvPolynomial S K) :=
  (fun g => monomial g (1 : K)) '' (G : Set (Expn S))

/-- `A_𝓜 = K[X^g : g ∈ G]`. -/
def orbitAlgebra (G : AddSubmonoid (Expn S)) : Subalgebra K (MvPolynomial S K) :=
  Algebra.adjoin K (monos G)

/-- `A_𝓜` is spanned by the monomials `X^g`, `g ∈ G`. -/
theorem orbitAlgebra_eq_span (G : AddSubmonoid (Expn S)) :
    Subalgebra.toSubmodule (orbitAlgebra G) = Submodule.span K (monos G) := by
  rw [orbitAlgebra, Algebra.adjoin_eq_span]
  congr 1
  let M0 : Submonoid (MvPolynomial S K) :=
    { carrier := monos G
      mul_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g + h, G.add_mem hg hh, by rw [monomial_mul_monomial, one_mul]⟩
      one_mem' := ⟨0, G.zero_mem, show monomial (0 : Expn S) (1 : K) = 1 by rw [← C_apply, C_1]⟩ }
  apply le_antisymm
  · intro x hx
    exact (Submonoid.closure_le (S := M0)).mpr subset_rfl hx
  · exact Submonoid.subset_closure

/-- Clearing denominators: `a ∈ span_ℚ ν(𝓜)` gives `k a + μ' = μ` with `k > 0` and
`μ, μ' ∈ G`. -/
theorem int_relation (G : AddSubmonoid (Expn S)) {a : Expn S}
    (h : Width.vec a ∈ Submodule.span ℚ (Width.vec '' (G : Set (Expn S)))) :
    ∃ k : ℕ, 0 < k ∧ ∃ μ ∈ G, ∃ μ' ∈ G, k • a + μ' = μ := by
  obtain ⟨l, hl, e⟩ := Finsupp.mem_span_image_iff_linearCombination ℚ |>.mp h
  have hsupp : ∀ g ∈ l.support, g ∈ G := fun g hg => (Finsupp.mem_supported ℚ l).mp hl hg
  let d : ℕ := ∏ g ∈ l.support, (l g).den
  have dpos : 0 < d := Finset.prod_pos fun g _ => (l g).den_pos
  let z : Expn S → ℤ := fun g => (l g).num * ∏ h ∈ l.support.erase g, ((l h).den : ℤ)
  have hz (g : Expn S) (hg : g ∈ l.support) : (z g : ℚ) = d * l g := by
    have hd : (d : ℚ) = (l g).den * ∏ h ∈ l.support.erase g, ((l h).den : ℚ) := by
      simp only [d]
      push_cast
      exact (Finset.mul_prod_erase l.support (fun h => ((l h).den : ℚ)) hg).symm
    rw [hd]
    simp only [z]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨d, dpos, ∑ g ∈ l.support, (z g).toNat • g,
    AddSubmonoid.sum_mem _ fun g hg => AddSubmonoid.nsmul_mem _ (hsupp g hg) _,
    ∑ g ∈ l.support, (-z g).toNat • g,
    AddSubmonoid.sum_mem _ fun g hg => AddSubmonoid.nsmul_mem _ (hsupp g hg) _, ?_⟩
  ext s
  have hs := congrFun e s
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Width.vec] at hs
  apply Nat.cast_injective (R := ℚ)
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  have key : ∑ g ∈ l.support, ((z g).toNat : ℚ) * (g s : ℚ) -
      ∑ g ∈ l.support, ((-z g).toNat : ℚ) * (g s : ℚ) = d * (a s : ℚ) := by
    rw [← Finset.sum_sub_distrib, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have t : ((z g).toNat : ℚ) - ((-z g).toNat : ℚ) = (z g : ℚ) := by
      exact_mod_cast Int.toNat_sub_toNat_neg (z g)
    rw [← sub_mul, t, hz g hg]
    ring
  linarith

/-- `X^a` is algebraic over `A_𝓜` when `k a + μ' = μ`, `k > 0`, `μ, μ' ∈ G`. -/
theorem monomial_isAlgebraic (G : AddSubmonoid (Expn S)) {a : Expn S} {k : ℕ} (hk : 0 < k)
    {μ μ' : Expn S} (hμ : μ ∈ G) (hμ' : μ' ∈ G) (e : k • a + μ' = μ) :
    IsAlgebraic (orbitAlgebra G) (monomial a (1 : K)) := by
  have mem (ν : Expn S) (h : ν ∈ G) : IsAlgebraic (orbitAlgebra G) (monomial ν (1 : K)) := by
    have e' : monomial ν (1 : K) = algebraMap (orbitAlgebra G) (MvPolynomial S K)
        ⟨monomial ν 1, Algebra.subset_adjoin ⟨ν, h, rfl⟩⟩ := rfl
    rw [e']
    exact isAlgebraic_algebraMap _
  have hy : monomial μ' (1 : K) ∈ nonZeroDivisors (MvPolynomial S K) :=
    mem_nonZeroDivisors_of_ne_zero (by simp)
  have hpow : IsAlgebraic (orbitAlgebra G) (monomial a (1 : K) ^ k) := by
    refine IsAlgebraic.of_mul hy (mem μ' hμ') ?_
    rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, add_comm, e]
    exact mem μ hμ
  exact hpow.of_pow hk

/-- A polynomial whose monomials are algebraic over `A_𝓜` is algebraic over it. -/
theorem isAlgebraic_of_support (G : AddSubmonoid (Expn S)) {P : MvPolynomial S K}
    (h : ∀ a ∈ P.support, IsAlgebraic (orbitAlgebra G) (monomial a (1 : K))) :
    IsAlgebraic (orbitAlgebra G) P := by
  rw [P.as_sum]
  refine Finset.sum_induction _ (IsAlgebraic (orbitAlgebra G)) (fun x y hx hy => hx.add hy)
    isAlgebraic_zero ?_
  intro a ha
  have e : monomial a (P.coeff a) = algebraMap (orbitAlgebra G) (MvPolynomial S K)
      (algebraMap K (orbitAlgebra G) (P.coeff a)) * monomial a 1 := by
    rw [← IsScalarTower.algebraMap_apply, MvPolynomial.algebraMap_eq, C_mul_monomial, mul_one]
  rw [e]
  exact (isAlgebraic_algebraMap _).mul (h a ha)

/-- A nonzero `P` algebraic over `A_𝓜` divides a nonzero element of `A_𝓜`. -/
theorem exists_multiple (G : AddSubmonoid (Expn S)) {P : MvPolynomial S K} (hP : P ≠ 0)
    (alg : IsAlgebraic (orbitAlgebra G) P) :
    ∃ R ∈ orbitAlgebra G, R ≠ 0 ∧ P ∣ R := by
  have ex : ∃ n, ∃ p : Polynomial (orbitAlgebra G), p ≠ 0 ∧ Polynomial.aeval P p = 0 ∧
      p.natDegree = n := by
    obtain ⟨p, hp, hz⟩ := alg
    exact ⟨_, p, hp, hz, rfl⟩
  obtain ⟨p, hp, hz, hn⟩ := Nat.find_spec ex
  have split := Polynomial.X_mul_divX_add p
  have c0 : p.coeff 0 ≠ 0 := by
    intro c
    rw [c, map_zero, add_zero] at split
    have hd : p.divX ≠ 0 := by
      intro h
      rw [h, mul_zero] at split
      exact hp split.symm
    have hz' : Polynomial.aeval P p.divX = 0 := by
      have := hz
      rw [← split, map_mul, Polynomial.aeval_X] at this
      exact (mul_eq_zero.mp this).resolve_left hP
    have deg0 : p.natDegree ≠ 0 := by
      intro h0
      apply hp
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, c, map_zero]
    have lt : p.divX.natDegree < Nat.find ex := by
      rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, ← hn]
      omega
    exact Nat.find_min ex lt ⟨p.divX, hd, hz', rfl⟩
  refine ⟨(p.coeff 0 : MvPolynomial S K), (p.coeff 0).2, fun h => c0 (Subtype.ext h), ?_⟩
  have h := hz
  rw [← split, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
  change P * Polynomial.aeval P p.divX + (p.coeff 0 : MvPolynomial S K) = 0 at h
  exact ⟨-(Polynomial.aeval P p.divX), by linear_combination h⟩

/-- The translate `F(z^{s(g)})` has the symbol `X^g B`. -/
theorem translate (hs : PrimeSet S) (B : Λ → RowRing S) (g : Expn S) :
    action hs (fun j => (PowerBasis.term g : RowRing S) * B j) =
      ArticleI.V (index S g) (action hs B) :=
  PowerBasis.shiftEq hs B (fun _ => g) (index S g) rfl

/-- The kernel criterion for a finitely supported family of translates. -/
theorem rational_iff_support (hs : PrimeSet S) (B : Λ → RowRing S)
    (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1) (l : Expn S →₀ K) :
    ∑ g ∈ l.support, l g • ArticleI.V (index S g) (action hs B) ∈ rational ↔
      P ∣ ∑ g ∈ l.support, l g • monomial g (1 : K) := by
  have h := Powers.rational_iff hs B den num eq red P lcm unit
    (fun g : ↥l.support => g.val) (fun g => l g.val)
  simp only [translate] at h
  rw [← Finset.sum_coe_sort l.support, ← Finset.sum_coe_sort l.support
    (fun g => l g • monomial g (1 : K))]
  exact h

/-- **Proposition `orbitcriterion`, first assertion.** If `E_Δ ⊆ span_ℚ ν(𝓜)`,
there is a nontrivial finite relation `∑ c_g F(z^{s(g)}) ∈ K(z)` with
`g ∈ G = ν(𝓜)`. -/
theorem orbit_relation (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1) (G : AddSubmonoid (Expn S))
    (hW : ∀ a ∈ P.support, Width.vec a ∈ Submodule.span ℚ (Width.vec '' (G : Set (Expn S)))) :
    ∃ l : Expn S →₀ K, l ≠ 0 ∧ (↑l.support ⊆ (G : Set (Expn S))) ∧
      ∑ g ∈ l.support, l g • ArticleI.V (index S g) (action hs B) ∈ rational := by
  have hP : P ≠ 0 := by rintro rfl; simp at unit
  have alg : IsAlgebraic (orbitAlgebra G) P := by
    refine isAlgebraic_of_support G fun a ha => ?_
    obtain ⟨k, hk, μ, hμ, μ', hμ', e⟩ := int_relation G (hW a ha)
    exact monomial_isAlgebraic G hk hμ hμ' e
  obtain ⟨R, hR, R0, hdvd⟩ := exists_multiple G hP alg
  have hspan : R ∈ Submodule.span K (monos G) := by
    rw [← orbitAlgebra_eq_span]
    exact hR
  obtain ⟨l, hl, e⟩ := Finsupp.mem_span_image_iff_linearCombination K |>.mp hspan
  have eR : ∑ g ∈ l.support, l g • monomial g (1 : K) = R := by
    rw [← e, Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨l, ?_, fun g hg => (Finsupp.mem_supported K l).mp hl hg, ?_⟩
  · rintro rfl
    apply R0
    rw [← e, map_zero]
  · rw [rational_iff_support hs B den num eq red P lcm unit l, eR]
    exact hdvd

/-- **Proposition `orbitcriterion`, first assertion with its converse.** A
nontrivial finite relation `∑ c_g F(z^{s(g)}) ∈ K(z)`, `g ∈ G = ν(𝓜)`, exists if
and only if `E_Δ ⊆ span_ℚ ν(𝓜)`. -/
theorem orbit_iff (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1) (G : AddSubmonoid (Expn S)) :
    (∃ l : Expn S →₀ K, l ≠ 0 ∧ (↑l.support ⊆ (G : Set (Expn S))) ∧
      ∑ g ∈ l.support, l g • ArticleI.V (index S g) (action hs B) ∈ rational) ↔
    ∀ a ∈ P.support, Width.vec a ∈ Submodule.span ℚ (Width.vec '' (G : Set (Expn S))) := by
  constructor
  · rintro ⟨l, l0, lG, rat⟩
    have hdvd := (rational_iff_support hs B den num eq red P lcm unit l).mp rat
    set R := ∑ g ∈ l.support, l g • monomial g (1 : K) with hR
    have coeffR (g : Expn S) : R.coeff g = l g := by
      rw [hR, MvPolynomial.coeff_sum]
      by_cases hg : g ∈ l.support
      · rw [Finset.sum_eq_single g]
        · simp
        · intro h _ hne
          simp [MvPolynomial.coeff_monomial, hne]
        · intro h; exact absurd hg h
      · rw [Finset.sum_eq_zero]
        · exact (Finsupp.notMem_support_iff.mp hg).symm
        · intro h hh
          have : h ≠ g := fun e => hg (e ▸ hh)
          simp [MvPolynomial.coeff_monomial, this]
    have R0 : R ≠ 0 := by
      intro h
      apply l0
      ext g
      rw [← coeffR g, h]
      simp
    have hsupp : ∀ a ∈ R.support, Width.vec a ∈
        Submodule.span ℚ (Width.vec '' (G : Set (Expn S))) := by
      intro a ha
      have : a ∈ l.support := by
        rw [Finsupp.mem_support_iff, ← coeffR a]
        exact mem_support_iff.mp ha
      exact Submodule.subset_span ⟨a, lG this, rfl⟩
    have h0 : constantCoeff P ≠ 0 := by rw [unit]; exact one_ne_zero
    exact Forms.support_le_of_dvd R0 hdvd h0 hsupp
  · exact orbit_relation hs B den num eq red P lcm unit G

/-- The exponent vectors of the elements of a submonoid `𝓜` of `(ℕ, ·)`:
`ν(𝓜) = {g : s(g) ∈ 𝓜}` (all of `ν(𝓜)` when `𝓜 ⊆ M_S`). -/
def expMonoid (M : Submonoid ℕ) : AddSubmonoid (Expn S) where
  carrier := {g | index S g ∈ M}
  add_mem' {g h} hg hh := by
    change index S (g + h) ∈ M
    rw [indexAdd]
    exact M.mul_mem hg hh
  zero_mem' := by
    change index S (0 : Expn S) ∈ M
    simp [index]

theorem mem_expMonoid (M : Submonoid ℕ) (g : Expn S) :
    g ∈ (expMonoid M : AddSubmonoid (Expn S)) ↔ index S g ∈ M := Iff.rfl

/-- **Proposition `orbitcriterion`, first assertion with its converse, for a
multiplicative monoid `𝓜`.** A nontrivial finite relation
`∑ c_m F(z^m) ∈ K(z)`, `m = s(g) ∈ 𝓜`, exists iff
`E_Δ ⊆ span_ℚ {ν(m) : m ∈ 𝓜}`. -/
theorem orbit_iff_monoid (hs : PrimeSet S) (B : Λ → RowRing S) (den num : Λ → PowerBasis.Pol S)
    (eq : ∀ j, (den j : RowRing S) * B j = num j)
    (red : ∀ j, IsRelPrime (den j) (num j))
    (P : PowerBasis.Pol S) (lcm : ∀ C : PowerBasis.Pol S, (∀ j, den j ∣ C) ↔ P ∣ C)
    (unit : constantCoeff P = 1) (M : Submonoid ℕ) :
    (∃ l : Expn S →₀ K, l ≠ 0 ∧ (∀ g ∈ l.support, index S g ∈ M) ∧
      ∑ g ∈ l.support, l g • ArticleI.V (index S g) (action hs B) ∈ rational) ↔
    ∀ a ∈ P.support, Width.vec a ∈
      Submodule.span ℚ (Width.vec '' {g : Expn S | index S g ∈ M}) :=
  orbit_iff hs B den num eq red P lcm unit (expMonoid M)

end
end CandidateI.Orbits
