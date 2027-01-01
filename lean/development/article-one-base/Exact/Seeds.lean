import Exact.Coordinates

/-! The monomial seed and the power-character seeds are multiplicative
on positive indices. Independence on the primitive rows follows directly
from independence of distinct monoid homomorphisms. -/
noncomputable section
namespace ArticleI
variable {S : Alphabet} {ι : Type}

def primitiveMonoid (hs : PrimeSet S) : Submonoid ℕ where
  carrier := {y | PrimitiveIndex S y}
  one_mem' := ⟨by decide,fun p => (hs _ p.property).not_dvd_one⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨Nat.mul_pos hx.1 hy.1,fun p hp => ?_⟩
    exact ((hs _ p.property).dvd_mul.mp hp).elim (hx.2 p) (hy.2 p)

def seed (c : ℕ →* K) : Series := PowerSeries.mk (fun n => if n = 0 then 0 else c n)

def seedUnit (S : Alphabet) (c : ℕ →* K) : RowRing S := fun a => c (index S a)

theorem isSeedUnit (S : Alphabet) (c : ℕ →* K) : IsUnit (seedUnit S c) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change IsUnit (c (index S 0))
  simp [index]

theorem seedShape (hs : PrimeSet S) (c : ℕ →* K) (y : Indices S) :
    profile S y (seed c) = seedUnit S c * MvPowerSeries.C (c y.val) := by
  apply MvPowerSeries.ext
  intro a
  rw [profileCoeff,seed,PowerSeries.coeff_mk,if_neg (Nat.mul_pos (indexPos hs a) y.property.1).ne',
    map_mul,MvPowerSeries.coeff_mul_C]
  rfl

theorem independentSeeds (hs : PrimeSet S) (c : ι → ℕ →* K)
    (diff : ∀ i j, i ≠ j → ∃ y : Indices S, c i y.val ≠ c j y.val) :
    LinearIndependent K (fun i (y : Indices S) => c i y.val) := by
  let d : ι → primitiveMonoid hs →* K := fun i => (c i).comp (primitiveMonoid hs).subtype
  have inj : Function.Injective d := by
    intro i j e
    by_contra hn
    obtain ⟨y,h⟩ := diff i j hn
    exact h (DFunLike.congr_fun e (show primitiveMonoid hs from y))
  exact (linearIndependent_monoidHom (primitiveMonoid hs) K).comp d inj

def impulse : ℕ →* K where
  toFun n := if n = 1 then 1 else 0
  map_one' := by simp
  map_mul' := by
    intro x y
    simp
    split_ifs <;> simp_all

theorem impulseSeed : seed impulse = PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rw [seed,PowerSeries.coeff_mk,PowerSeries.coeff_X]
  by_cases h : n = 0 <;> simp [h,impulse]

theorem powerSeed (χ : ℕ →* K) (k n : ℕ) (hn : 0 < n) :
    PowerSeries.coeff n (seed ((Nat.castRingHom K).toMonoidHom ^ k * χ)) = (n:K)^k * χ n := by
  simp [seed,hn.ne']

variable [Fintype ι]

theorem multiplicativeFree (hs : PrimeSet S) (c : ι → ℕ →* K)
    (diff : ∀ i j, i ≠ j → ∃ y : Indices S, c i y.val ≠ c j y.val)
    (A : ι → RowRing S) (h : ∀ y : Indices S, ∑ i, A i * profile S y (seed (c i)) = 0) :
    ∀ i, A i = 0 := by
  apply seedFree (independentSeeds hs c diff) A (fun i => seedUnit S (c i))
    (fun i => isSeedUnit _ _)
  intro y
  simpa only [seedShape hs,mul_assoc] using h y

theorem multiplicativeCriterion (hs : PrimeSet S) (c : ι → ℕ →* K)
    (diff : ∀ i j, i ≠ j → ∃ y : Indices S, c i y.val ≠ c j y.val)
    (A : ι → MvPolynomial S K) (P : MvPolynomial S K) :
    (∃ f : Series, PowerSeries.constantCoeff f = 0 ∧
      applyOp S P f = ∑ i, applyOp S (A i) (seed (c i))) ↔
      ∀ i, ∃ B : MvPolynomial S K, MvPolynomial.constantCoeff B = 1 ∧ P ∣ B*A i := by
  apply seedCriterion hs P _ _ (fun i => seed (c i)) A rfl (independentSeeds hs c diff)
    (fun i => seedUnit S (c i)) (fun i => isSeedUnit _ _) (fun i => seedShape hs _)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [applyOp,map_sum]
  apply Finset.sum_eq_zero
  intro a _
  simp [V,seed]
end ArticleI
