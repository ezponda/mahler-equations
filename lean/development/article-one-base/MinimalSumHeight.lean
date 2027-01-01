import WindowBlocks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Convert primitive-tuple finiteness into one isolation threshold. -/
namespace ArticleI.Manuscript
open Filter

/-- This is the quantitative use of the primitive-tuple finiteness
theorem. The finite set can have an ineffective bound. -/
theorem heightBoundFromFiniteness {A : Type} (height cost : A → ℝ)
    (γ ε : ℝ) (positive : 0 < γ) (slack : 0 < ε)
    (finite : {a | cost a ≤ (height a) ^ (γ/(γ+ε))}.Finite) :
    ∀ᶠ L : ℝ in atTop, ∀ a, cost a ≤ L^γ → height a ≤ L^(γ+ε) := by
  have coeff : 0 < γ+ε := add_pos positive slack
  obtain ⟨bound,hbound⟩ := (finite.image height).bddAbove
  have cutoff := (tendsto_rpow_atTop coeff).eventually_ge_atTop (bound+1)
  filter_upwards [cutoff,eventually_ge_atTop (1:ℝ)] with L above one
  intro a ca
  by_contra violation
  have order : L^(γ+ε) < height a := lt_of_not_ge violation
  have raised := Real.rpow_lt_rpow (Real.rpow_nonneg (by linarith) _) order
    (div_pos positive coeff)
  have reduce : (L^(γ+ε))^(γ/(γ+ε)) = L^γ := by
    rw [← Real.rpow_mul (by linarith)]
    congr 1
    field_simp [coeff.ne']
  rw [reduce] at raised
  have h := hbound ⟨a,ca.trans raised.le,rfl⟩
  linarith

/-- Transport the primitive height bound through any normalization
which lowers the outside-alphabet cost and preserves the bound on
all ratios. The input is used for one tuple at the chosen scale. -/
theorem ratioBoundFromFiniteness {A Y I : Type} (height cost : A → ℝ) (original : Y → ℝ)
    (ratio : Y → I → I → ℝ) (normalize : Y → A)
    (costDown : ∀ y, cost (normalize y) ≤ original y)
    (heightUp : ∀ y i j, ratio y i j ≤ height (normalize y))
    (γ ε : ℝ) (positive : 0 < γ) (slack : 0 < ε)
    (finite : {a | cost a ≤ (height a) ^ (γ/(γ+ε))}.Finite) :
    ∀ᶠ L : ℝ in atTop, ∀ y, original y ≤ L^γ → ∀ i j, ratio y i j ≤ L^(γ+ε) := by
  filter_upwards [heightBoundFromFiniteness height cost γ ε positive slack finite] with L bound
  exact fun y hy i j => (heightUp y i j).trans (bound _ ((costDown y).trans hy))

open Finset in
/-- Removing the common gcd of a nonzero labelled tuple preserves
every zero subsum and gives a primitive integral tuple. -/
theorem primitiveMinimalTuple {I : Type} [Fintype I] [Nonempty I]
    (y : I → ℤ) (nz : ∀ i, y i ≠ 0) :
    ∃ (g : ℕ) (z : I → ℤ), 0 < g ∧ (∀ i, y i = (g:ℤ)*z i) ∧
      (∀ i, z i ≠ 0) ∧ (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
      ∀ t : Finset I, (∑ i ∈ t, y i) = 0 ↔ (∑ i ∈ t, z i) = 0 := by
  classical
  let g := univ.gcd (fun i => (y i).natAbs)
  have gd (i : I) : g ∣ (y i).natAbs := Finset.gcd_dvd (mem_univ i)
  have gp : 0 < g := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact Nat.pos_of_dvd_of_pos (gd i) (Int.natAbs_pos.mpr (nz i))
  have gn : (g : ℤ) ≠ 0 := by exact_mod_cast gp.ne'
  let z (i : I) := y i / (g:ℤ)
  have read (i : I) : y i = (g:ℤ)*z i := by
    have d : (g:ℤ) ∣ y i := by
      rw [← Int.dvd_natAbs]
      exact_mod_cast gd i
    exact (by simpa [z,mul_comm] using (Int.ediv_mul_cancel d).symm)
  refine ⟨g,z,gp,read,fun i h => nz i (by rw [read i,h,mul_zero]),?_,?_⟩
  · intro k hk
    have dv : g*k ∣ g := by
      apply Finset.dvd_gcd
      intro i _
      have value : (y i).natAbs = g*(z i).natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs (read i)
      rw [value]
      exact Nat.mul_dvd_mul_left _ (hk i)
    exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_left gp (by simpa using dv : g*k ∣ g*1))
  · intro t
    simp_rw [read,← mul_sum,mul_eq_zero,gn,false_or]

open Finset in
/-- The factor left after removing all prime powers in the alphabet. -/
def outsideBandMass (S : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors with p ∉ S, p^n.factorization p

open Finset in
theorem outsideBandMass_pos (S : Finset ℕ) (n : ℕ) : 0 < outsideBandMass S n := by
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

open Finset in
theorem outsideBandMass_dvd (S : Finset ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (divides : m ∣ n) : outsideBandMass S m ∣ outsideBandMass S n := by
  unfold outsideBandMass
  apply Dvd.dvd.trans _ (prod_dvd_prod_of_subset _ _ _ (filter_subset_filter _
    (Nat.primeFactors_mono divides hn)))
  apply prod_dvd_prod_of_dvd
  intro p _
  exact Nat.pow_dvd_pow _ ((Nat.factorization_le_iff_dvd hm hn).mpr divides p)

/-- After positive common-factor normalization, the product of the
outside-alphabet parts can only decrease. -/
theorem primitiveBandMassLe {I : Type} [Fintype I] (S : Finset ℕ) (y z : I → ℤ)
    (g : ℕ) (scale : ∀ i, y i = (g:ℤ)*z i) (yn : ∀ i, y i ≠ 0) (zn : ∀ i, z i ≠ 0) :
    (∏ i, outsideBandMass S (z i).natAbs) ≤ ∏ i, outsideBandMass S (y i).natAbs := by
  apply Finset.prod_le_prod
  intro i _
  apply Nat.le_of_dvd (outsideBandMass_pos S _)
  apply outsideBandMass_dvd S (Int.natAbs_ne_zero.mpr (zn i)) (Int.natAbs_ne_zero.mpr (yn i))
  refine ⟨g,?_⟩
  rw [scale i,Int.natAbs_mul,Int.natAbs_natCast,mul_comm]

/-- Ordinary height of a ratio of two nonzero integer terms. -/
def bandRatioHeight (a b : ℤ) : ℕ :=
  max (a.natAbs / a.natAbs.gcd b.natAbs) (b.natAbs / a.natAbs.gcd b.natAbs)

theorem bandRatioHeightLe (a b : ℤ) : bandRatioHeight a b ≤ max a.natAbs b.natAbs :=
  max_le_max (Nat.div_le_self _ _) (Nat.div_le_self _ _)

/-- The ratio height is unchanged when both terms are rescaled by
the common positive integer gcd. -/
theorem bandRatioHeightScale (a b : ℤ) (g : ℕ) (positive : 0 < g) :
    bandRatioHeight ((g:ℤ)*a) ((g:ℤ)*b) = bandRatioHeight a b := by
  simp only [bandRatioHeight,Int.natAbs_mul,Int.natAbs_natCast,Nat.gcd_mul_left,
    Nat.mul_div_mul_left _ _ positive]

open Finset in
def minimalTupleHeight {I : Type} [Fintype I] (z : I → ℤ) : ℕ :=
  univ.sup fun i => (z i).natAbs

open Finset in
/-- The arithmetic finiteness input is stated separately at the exact
primitive minimal tuples. -/
def PrimitiveBandFiniteness (S : Finset ℕ) (I : Type) [Fintype I] : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → Set.Finite
    {z : I → ℤ | (∀ i, z i ≠ 0) ∧ MinimalZeroBlock z univ ∧
      (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) ∧
      ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) ≤ (minimalTupleHeight z : ℝ)^θ}

open Finset in
/-- Minimal sums in the isolation proof, conditional only on the
arithmetic finiteness result at the fixed alphabet and length. -/
theorem minimalIntegerSumRatios {I : Type} [Fintype I] [Nonempty I] (S : Finset ℕ)
    (evertse : PrimitiveBandFiniteness S I) (γ ε : ℝ) (positive : 0 < γ) (slack : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ y : I → ℤ, (∀ i, y i ≠ 0) → MinimalZeroBlock y univ →
      ((∏ i, outsideBandMass S (y i).natAbs : ℕ) : ℝ) ≤ L^γ →
      ∀ i j, (bandRatioHeight (y i) (y j) : ℝ) ≤ L^(γ+ε) := by
  let primitive := {z : I → ℤ // (∀ i, z i ≠ 0) ∧ MinimalZeroBlock z univ ∧
    ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1}
  let height (z : primitive) : ℝ := minimalTupleHeight z.val
  let cost (z : primitive) : ℝ := (∏ i, outsideBandMass S (z.val i).natAbs : ℕ)
  have size : {z : primitive | cost z ≤ (height z)^(γ/(γ+ε))}.Finite := by
    have ep : 0 < γ+ε := add_pos positive slack
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (evertse _ (div_pos positive ep) ((div_lt_one ep).mpr (by linarith))).subset
    rintro z ⟨z',hz,rfl⟩
    exact ⟨z'.property.1,z'.property.2.1,z'.property.2.2,hz⟩
  filter_upwards [heightBoundFromFiniteness height cost γ ε positive slack size] with L bound
  intro y nz block hy i j
  obtain ⟨g,z,gp,read,zn,prim,subsum⟩ := primitiveMinimalTuple y nz
  have bz : MinimalZeroBlock z univ :=
    ⟨block.1,(subsum _).mp block.2.1,fun t ht nonempty hz =>
      block.2.2 t ht nonempty ((subsum _).mpr hz)⟩
  let q : primitive := ⟨z,zn,bz,prim⟩
  have down : cost q ≤ ((∏ i, outsideBandMass S (y i).natAbs : ℕ) : ℝ) := by
    change ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) ≤ _
    exact_mod_cast primitiveBandMassLe S y z g read nz zn
  have mass := down.trans hy
  have maximum (h : I) : (z h).natAbs ≤ minimalTupleHeight z :=
    le_sup (f := fun i => (z i).natAbs) (mem_univ h)
  have ratio : bandRatioHeight (z i) (z j) ≤ minimalTupleHeight z :=
    (bandRatioHeightLe _ _).trans (max_le (maximum i) (maximum j))
  rw [read i,read j,bandRatioHeightScale _ _ _ gp]
  have rh : (bandRatioHeight (z i) (z j) : ℝ) ≤ height q := by
    change (bandRatioHeight (z i) (z j) : ℝ) ≤ (minimalTupleHeight z : ℝ)
    exact_mod_cast ratio
  exact rh.trans (bound q mass)

open Finset in
/-- The arithmetic mass is exactly the integer with the alphabet's
prime-power divisors removed. -/
theorem outsideBandMassFactor (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    outsideBandMass S n * (∏ p ∈ n.primeFactors with p ∈ S, p^n.factorization p) = n := by
  classical
  unfold outsideBandMass
  rw [prod_filter_not_mul_prod_filter]
  exact Nat.prod_factorization_pow_eq_self hn

end ArticleI.Manuscript
