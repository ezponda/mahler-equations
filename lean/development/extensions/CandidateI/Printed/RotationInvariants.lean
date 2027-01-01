import CandidateI.Printed.RotatedSymbols
import ArticleOne.I4BasePrimitiveSeeds
import OperatorSeriesRead
import Exact.DropPrime
import Exact.SectionFamily
import Symbols

/-!
# Section 5.1 (`rotinv`): the rotation invariants, facts (F1), (F2), (F3), and Lemma 5.8 inside `𝒬_T / I_p`

Article I, Section 5 (`orders.tex`, lines 64 to 133). `S` is a finite set of primes, `T ⊆ S` the set of
variables allowed in the denominators; numerators and conductors of the seeds use all of `S`.
`ClassesOn hs T` is `𝒬_T`: the classes `F_B + K(z)` of the vectors `B` of fractions `N/D`, `D(0) = 1`, `D` in the
variables of `T`, with seeds of conductor supported on `S`. By Lemma 3.2 (`rational_iff_polynomial`,
`classMap_injective`) it is the same to speak of the class of `B` or of the class of `F_B`. `Γ` acts by
`rotateClass g`, `f(z) ↦ f(ξz)`.

* `increment_mem`: (F1), `Δ_ξ 𝒬_T ⊆ 𝒬_{T'}`, `T' = T \ {p}`; `rotate_mem`: `𝒬_T` and `𝒬_{T'}` are stable under `Γ`;
  `increment_high`: for `ξ^{p^n} = 1` only the sections of index `a < n` contribute;
* `rotated_copies_inside`: Lemma 5.8 with the sum of the `g_i V` taken inside `𝒬_T / I_p`;
* `fixed_iff`: (F2), the description of `I_p`; `fixed_inter`: (F3), `I_p ∩ 𝒬_{T'} = 0`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base.Operators MvPolynomial
open I4Descenso.PrintedRotation (labelPrimes)
open scoped Classical

noncomputable section
namespace CandidateI.Printed.Invariants

variable {S T : Alphabet} {p : ℕ}

/-! ### Seeds with conductor supported on `S` -/

/-- The span of the `Θ(z^d)`, with `d` and the conductor of `Θ` supported on `S`. -/
def smoothSeeds (S : Alphabet) : Submodule K Series := Submodule.span K
  {f | ∃ d : ℕ, 0 < d ∧ d.primeFactors ⊆ S ∧ ∃ Θ : Option Label, labelPrimes Θ ⊆ S ∧ f = V d (basisSeed Θ)}

theorem dilate_smooth {d : ℕ} (hd : 0 < d) (sub : d.primeFactors ⊆ S) {f : Series}
    (hf : f ∈ smoothSeeds S) : V d f ∈ smoothSeeds S := by
  rw [Vexpand hd.ne']
  change f ∈ (smoothSeeds S).comap (PowerSeries.expand d hd.ne').toLinearMap
  refine (Submodule.span_le.mpr ?_) hf
  rintro f ⟨e, he, se, Θ, hΘ, rfl⟩
  change PowerSeries.expand d hd.ne' (V e (basisSeed Θ)) ∈ smoothSeeds S
  rw [← Vexpand]
  refine Submodule.subset_span ⟨d * e, Nat.mul_pos hd he, ?_, Θ, hΘ, Vcompose hd.ne' he.ne' _⟩
  rw [Nat.primeFactors_mul hd.ne' he.ne']
  exact Finset.union_subset sub se

theorem mask_smooth {Θ : Option Label} (hΘ : labelPrimes Θ ⊆ S) {s : Finset ℕ} (hs : PrimeSet s)
    (sub : s ⊆ S) : masked (seedSequence Θ) s ∈ smoothSeeds S := by
  induction s using Finset.induction_on with
  | empty =>
    have e : masked (seedSequence Θ) ∅ = basisSeed Θ := by
      refine PowerSeries.ext fun n => ?_
      simp [masked, basisSeed, seed]
    rw [e]
    exact Submodule.subset_span ⟨1, one_pos, by simp, Θ, hΘ, (Vone _).symm⟩
  | @insert q s h ih =>
    have hq := hs q (Finset.mem_insert_self _ _)
    have ht : PrimeSet s := fun r hr => hs r (Finset.mem_insert_of_mem hr)
    have hs' := ih ht fun r hr => sub (Finset.mem_insert_of_mem hr)
    rw [maskStep _ ht hq h]
    refine (smoothSeeds S).sub_mem hs' ((smoothSeeds S).smul_mem _ (dilate_smooth hq.pos ?_ hs'))
    rw [hq.primeFactors]
    exact Finset.singleton_subset_iff.mpr (sub (Finset.mem_insert_self _ _))

theorem weighted_smooth {M : ℕ} [NeZero M] (sub : M.primeFactors ⊆ S) (χ : DirichletCharacter K M)
    (k : ℕ) : weighted χ k ∈ smoothSeeds S := by
  let a : Label := ⟨χ.conductor, Nat.pos_of_ne_zero χ.conductor_ne_zero,
    χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, k⟩
  have ha : labelPrimes (some a) ⊆ S :=
    (Nat.primeFactors_mono χ.conductor_dvd_level (NeZero.ne M)).trans sub
  have e : weighted χ k = masked (seedSequence (some a)) M.primeFactors := by
    refine PowerSeries.ext fun n => ?_
    by_cases hz : n = 0
    · simp [weighted, masked, hz]
    by_cases h : n.Coprime M
    · have u (q) (hq : q ∈ M.primeFactors) : ¬ q ∣ n := fun hn =>
        (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, (Nat.mem_primeFactors.mp hq).1, hn,
          (Nat.mem_primeFactors.mp hq).2.1⟩) h
      have e := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
      simp only [Int.cast_natCast] at e
      rw [weighted, masked, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right hz,
        ite_eq_left ⟨hz, u⟩]
      simp [seedSequence, labelValue, a, e]
    · obtain ⟨q, hq, hn, hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hn' : ¬ (∀ q ∈ M.primeFactors, ¬ q ∣ n) :=
        fun f => f q (Nat.mem_primeFactors.mpr ⟨hq, hm, NeZero.ne _⟩) hn
      have e := (χ.apply_eq_zero_iff n).mpr (mt Nat.isCoprime_iff_coprime.mp h)
      simp only [Int.cast_natCast] at e
      rw [weighted, masked, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right hz,
        ite_eq_right (fun x => hn' x.2), e, mul_zero]
  rw [e]
  exact mask_smooth ha (fun _ h => (Nat.mem_primeFactors.mp h).1) sub

theorem unit_progression_smooth {M : ℕ} [NeZero M] (sub : M.primeFactors ⊆ S) {a : ℕ}
    (ha : a.Coprime M) (k : ℕ) : progression M a k ∈ smoothSeeds S := by
  let _ : NeZero (Monoid.exponent (ZMod M)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  let _ := enoughK (Monoid.exponent (ZMod M)ˣ)
  have ht : (M.totient : K) ≠ 0 := Nat.cast_ne_zero.mpr
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  let u := (a : ZMod M)
  have hu : IsUnit u := (ZMod.isUnit_iff_coprime _ _).mpr ha
  have eq : progression M a k = (M.totient : K)⁻¹ •
      ∑ χ : DirichletCharacter K M, χ u⁻¹ • weighted χ k := by
    refine PowerSeries.ext fun n => ?_
    by_cases h : n = 0
    · simp [progression, weighted, h]
    have e := DirichletCharacter.sum_char_inv_mul_char_eq K hu (n : ZMod M)
    simp only [progression, PowerSeries.coeff_mk, map_smul, map_sum, smul_eq_mul, weighted, h, ite_false,
      ne_eq, not_false_eq_true, true_and]
    simp_rw [← mul_assoc, mul_right_comm _ ((n : K) ^ k), ← Finset.sum_mul, e]
    unfold u
    simp only [ZMod.natCast_eq_natCast_iff]
    split <;> simp [ht]
  rw [eq]
  exact (smoothSeeds S).smul_mem _ (Submodule.sum_mem _ fun χ _ =>
    (smoothSeeds S).smul_mem _ (weighted_smooth sub χ k))

theorem progression_smooth {M : ℕ} [NeZero M] (sub : M.primeFactors ⊆ S) (a k : ℕ) :
    progression M a k ∈ smoothSeeds S := by
  let d := a.gcd M
  have hd : 0 < d := Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))
  have dm : d * (M / d) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have da : d * (a / d) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have nz : NeZero (M / d) := ⟨fun h => NeZero.ne M (by rw [← dm, h, mul_zero])⟩
  have eq : progression M a k = (d : K) ^ k • V d (progression (M / d) (a / d) k) := by
    refine PowerSeries.ext fun n => ?_
    by_cases hn : d ∣ n
    · obtain ⟨m, rfl⟩ := hn
      have e : a ≡ d * m [MOD M] ↔ a / d ≡ m [MOD M / d] := by
        simpa only [da, dm] using
          (Nat.ModEq.mul_left_cancel_iff' (a := a / d) (b := m) (m := M / d) hd.ne')
      rw [progression, map_smul, V, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hd, progression, PowerSeries.coeff_mk]
      simp [hd.ne', e, mul_pow, mul_ite]
    · have h : ¬ a ≡ n [MOD M] := fun g =>
        hn ((g.dvd_iff (Nat.gcd_dvd_right a M)).mp (Nat.gcd_dvd_left a M))
      simp [progression, V, h, hn]
  rw [eq]
  refine (smoothSeeds S).smul_mem _ (dilate_smooth hd
    ((Nat.primeFactors_mono (Nat.gcd_dvd_right a M) (NeZero.ne M)).trans sub)
    (unit_progression_smooth ?_ (Nat.coprime_div_gcd_div_gcd hd) k))
  exact (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a M)) (NeZero.ne M)).trans sub

theorem coeff_increment (f : Series) (g : Rot p) (n : ℕ) :
    PowerSeries.coeff n (increment f g) = (rootVal p g ^ n - 1) * PowerSeries.coeff n f := by
  rw [increment, map_sub, sub_mul, one_mul]
  change PowerSeries.coeff n (PowerSeries.rescale (rootVal p g) f) - _ = _
  rw [PowerSeries.coeff_rescale]

/-- The increment of a seed: dilations by integers supported on `S` of seeds with conductor supported on
`S`. -/
theorem increment_seed (hp : p.Prime) (pS : p ∈ S) {Θ : Option Label} (hΘ : labelPrimes Θ ⊆ S)
    (g : Rot p) : increment (basisSeed Θ) g ∈ smoothSeeds S := by
  cases Θ with
  | none =>
    have e : increment (basisSeed none) g = (rootVal p g - 1) • V 1 (basisSeed none) := by
      refine PowerSeries.ext fun n => ?_
      rw [coeff_increment, map_smul, Vone, smul_eq_mul]
      by_cases h : n = 1
      · rw [h, pow_one]
      · have z : PowerSeries.coeff n (basisSeed none) = 0 := by
          rw [basisSeed, seed, PowerSeries.coeff_mk]
          change (if n = 0 then 0 else if n = 1 then 1 else 0) = (0 : K)
          rw [ite_eq_right h, ite_self]
        rw [z, mul_zero, mul_zero]
    rw [e]
    exact (smoothSeeds S).smul_mem _ (Submodule.subset_span ⟨1, one_pos, by simp, none, hΘ, rfl⟩)
  | some a =>
    obtain ⟨j, hj⟩ := g.property
    have root : rootVal p g ^ p ^ j = 1 := by
      change g.val.val ^ p ^ j = 1
      rw [← Units.val_pow_eq_pow_val, hj]
      rfl
    let M := a.level * p ^ j
    have pos : 0 < M := Nat.mul_pos a.positive (pow_pos hp.pos j)
    have nz : NeZero M := ⟨pos.ne'⟩
    have sub : M.primeFactors ⊆ S := by
      rw [Nat.primeFactors_mul a.positive.ne' (pow_pos hp.pos j).ne']
      refine Finset.union_subset hΘ fun q hq => ?_
      have h := Nat.mem_primeFactors.mp hq
      rw [(Nat.prime_dvd_prime_iff_eq h.1 hp).mp (h.1.dvd_of_dvd_pow h.2.1)]
      exact pS
    have e : increment (basisSeed (some a)) g = ∑ r ∈ Finset.range M,
        ((rootVal p g ^ r - 1) * a.χ (r : ZMod a.level)) • progression M r a.weight := by
      refine PowerSeries.ext fun n => ?_
      rw [coeff_increment, I4Base.PrimitiveSeeds.characterCoeff, map_sum]
      by_cases hn : n = 0
      · rw [ite_eq_left hn, mul_zero]
        refine (Finset.sum_eq_zero fun r _ => ?_).symm
        rw [map_smul, progression, PowerSeries.coeff_mk, ite_eq_right (fun h => h.1 hn), smul_zero]
      rw [ite_eq_right hn, Finset.sum_eq_single (n % M)]
      · rw [map_smul, progression, PowerSeries.coeff_mk, ite_eq_left ⟨hn, Nat.mod_modEq n M⟩, smul_eq_mul]
        have h1 : rootVal p g ^ (n % M) = rootVal p g ^ n := by
          have d : p ^ j ∣ M := Dvd.intro_left _ rfl
          refine pow_eq_pow_of_modEq ?_ root
          exact (Nat.mod_modEq n M).of_dvd d
        have h2 : ((n % M : ℕ) : ZMod a.level) = (n : ZMod a.level) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((Nat.mod_modEq n M).of_dvd (Dvd.intro _ rfl))
        rw [h1, h2]
        ring
      · intro r hr ne
        rw [map_smul, progression, PowerSeries.coeff_mk, ite_eq_right, smul_zero]
        rintro ⟨-, h⟩
        refine ne ?_
        rw [← h, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      · exact fun h => absurd (Finset.mem_range.mpr (Nat.mod_lt n pos)) h
    rw [e]
    exact Submodule.sum_mem _ fun r _ => (smoothSeeds S).smul_mem _ (progression_smooth sub r a.weight)

/-! ### Rows of power series -/

/-- `f ↦ B(V) f`, for a row `B` of power series. -/
def rowMap (hs : PrimeSet S) (B : RowRing S) : Series →ₗ[K] Series where
  toFun f := operateRow hs B f
  map_add' f g := by
    refine profileExt hs ?_ fun y hy => ?_
    · rw [operateRow_zeroCoeff, map_add, operateRow_zeroCoeff, operateRow_zeroCoeff, add_zero]
    · rw [operateRow_profile hs _ _ hy, map_add, map_add, operateRow_profile hs _ _ hy,
        operateRow_profile hs _ _ hy, mul_add]
  map_smul' c f := by
    refine profileExt hs ?_ fun y hy => ?_
    · rw [operateRow_zeroCoeff, RingHom.id_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_smul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, operateRow_zeroCoeff, smul_zero]
    · rw [operateRow_profile hs _ _ hy, map_smul, RingHom.id_apply, map_smul, operateRow_profile hs _ _ hy,
        mul_smul_comm]

theorem rowMap_dilate (hs : PrimeSet S) (B : RowRing S) (a : S →₀ ℕ) (f : Series) :
    operateRow hs B (V (index S a) f) = operateRow hs (B * (monomial a (1 : K) : MvPolynomial S K)) f := by
  refine profileExt hs ?_ fun y hy => ?_
  · rw [operateRow_zeroCoeff, operateRow_zeroCoeff]
  · rw [operateRow_profile hs _ _ hy, operateRow_profile hs _ _ hy, ← opMonomial, rowAction hs hy, mul_assoc]

/-- `∑_Θ B_Θ(V) Θ` for a vector of power series. -/
def total (hs : PrimeSet S) : Vectors S →ₗ[K] Series :=
  Finsupp.lsum K fun Θ => operatorSeries hs (basisSeed Θ)

/-- The vectors whose seeds have conductor supported on `S`. -/
def Conductors (S : Alphabet) : Submodule K (Vectors S) where
  carrier := {B | ∀ Θ, B Θ ≠ 0 → labelPrimes Θ ⊆ S}
  zero_mem' Θ h := absurd rfl h
  add_mem' := by
    intro A B hA hB Θ h
    by_cases a : A Θ = 0
    · refine hB Θ fun b => h ?_
      rw [Finsupp.add_apply, a, b, add_zero]
    · exact hA Θ a
  smul_mem' := by
    intro c B hB Θ h
    refine hB Θ fun b => h ?_
    rw [Finsupp.smul_apply, b, smul_zero]

/-- The series `∑_Θ B_Θ(V) Θ`, `B_Θ` power series, with conductors supported on `S`. -/
def formal (hs : PrimeSet S) : Submodule K Series := (Conductors S).map (total hs)

theorem row_formal (hs : PrimeSet S) (B : RowRing S) {Θ : Option Label} (hΘ : labelPrimes Θ ⊆ S) :
    operateRow hs B (basisSeed Θ) ∈ formal hs := by
  refine Submodule.mem_map.mpr ⟨Finsupp.single Θ B, fun Θ' h => ?_, ?_⟩
  · by_cases e : Θ = Θ'
    · rwa [← e]
    · exact absurd (Finsupp.single_eq_of_ne (Ne.symm e)) h
  · exact Finsupp.lsum_single K (fun Θ => operatorSeries hs (basisSeed Θ)) Θ B

theorem smooth_formal (hs : PrimeSet S) (B : RowRing S) {f : Series} (hf : f ∈ smoothSeeds S) :
    operateRow hs B f ∈ formal hs := by
  change f ∈ (formal hs).comap (rowMap hs B)
  refine (Submodule.span_le.mpr ?_) hf
  rintro f ⟨d, hd, sub, Θ, hΘ, rfl⟩
  obtain ⟨a, rfl⟩ := indexCovers hs hd sub
  change operateRow hs B (V (index S a) (basisSeed Θ)) ∈ formal hs
  rw [rowMap_dilate hs B a]
  exact row_formal hs _ hΘ

/-- The part of `B` with the exponents `a` for which `ξ^{s(a)} = η`. -/
def part (g η : Rot p) (B : RowRing S) : RowRing S :=
  fun a => if g ^ index S a = η then MvPowerSeries.coeff a B else 0

theorem increment_row (hs : PrimeSet S) (B : RowRing S) (f : Series) (g : Rot p) (G : Finset (Rot p))
    (closed : ∀ d : ℕ, g ^ d ∈ G) :
    increment (operateRow hs B f) g = ∑ η ∈ G, operateRow hs (part g η B) (increment f η) := by
  refine profileExt hs ?_ fun y hy => MvPowerSeries.ext fun a => ?_
  · rw [incrementZero, map_sum]
    exact (Finset.sum_eq_zero fun η _ => operateRow_zeroCoeff _ _ _).symm
  · rw [profileCoeff, coeff_increment, ← profileCoeff, operateRow_profile hs _ _ hy, map_sum, map_sum]
    simp only [operateRow_profile hs _ _ hy, MvPowerSeries.coeff_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have split : index S a = index S u.1 * index S u.2 := by
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hu, indexAdd]
    have value (η : Rot p) : MvPowerSeries.coeff u.1 (part g η B) =
        if g ^ index S u.1 = η then MvPowerSeries.coeff u.1 B else 0 := rfl
    simp only [value, profileCoeff, coeff_increment, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (closed _), map_pow, ← pow_mul, split, mul_assoc (index S u.1)]
    ring

theorem increment_formal (hp : p.Prime) (hs : PrimeSet S) (pS : p ∈ S) {f : Series} (hf : f ∈ formal hs)
    (g : Rot p) : increment f g ∈ formal hs := by
  obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.mp hf
  have e : increment (total hs B) g =
      ∑ Θ ∈ B.support, increment (operateRow hs (B Θ) (basisSeed Θ)) g := by
    simp only [increment, Finset.sum_sub_distrib, ← map_sum]
    rfl
  rw [e]
  refine Submodule.sum_mem _ fun Θ hΘ => ?_
  obtain ⟨n, hn⟩ := g.property
  let G := (Finset.range (p ^ n)).image fun j => g ^ j
  have closed (d : ℕ) : g ^ d ∈ G := Finset.mem_image.mpr
    ⟨d % p ^ n, Finset.mem_range.mpr (Nat.mod_lt d (pow_pos hp.pos _)),
      pow_eq_pow_of_modEq (Nat.mod_modEq d _) (Subtype.ext hn)⟩
  rw [increment_row hs _ _ g G closed]
  exact Submodule.sum_mem _ fun η _ =>
    smooth_formal hs _ (increment_seed hp pS (hB Θ (Finsupp.mem_support_iff.mp hΘ)) η)

/-! ### From an equation over `T` to a vector with denominators in `T` -/

section Widen
variable {U : Alphabet}

/-- The inclusion of the variables. -/
def inclusion (h : S ⊆ U) : S ↪ U :=
  ⟨includePrime h, fun _ _ e => Subtype.ext (congrArg (fun x : U => x.val) e)⟩

theorem index_inclusion (h : S ⊆ U) (a : S →₀ ℕ) : index U (Finsupp.embDomain (inclusion h) a) = index S a := by
  rw [index, index]
  symm
  refine Finset.prod_of_injOn (inclusion h) (inclusion h).injective.injOn (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun q _ hq => ?_) fun q _ => ?_
  · rw [Finsupp.embDomain_of_notMem_range _ _ _ fun ⟨r, hr⟩ => hq ⟨r, Finset.mem_coe.mpr (Finset.mem_univ _), hr⟩,
      pow_zero]
  · rw [Finsupp.embDomain_apply_self]
    rfl

theorem mem_terms (hs : PrimeSet S) (n : ℕ) (a : S →₀ ℕ) : a ∈ operatorTerms hs n ↔ index S a < n + 1 := by
  simp [operatorTerms]

/-- A row over `S`, read over a larger alphabet, acts in the same way. -/
theorem operate_widen (hs : PrimeSet S) (hU : PrimeSet U) (h : S ⊆ U) (B : RowRing S) {f : Series}
    (zf : PowerSeries.constantCoeff f = 0) :
    operateRow hU (MvPowerSeries.rename (inclusion h) B) f = operateRow hs B f := by
  refine PowerSeries.ext fun n => ?_
  rw [operateRow_read hU _ zf, operateRow_read hs _ zf]
  symm
  refine Finset.sum_of_injOn (Finsupp.embDomain (inclusion h)) (Finsupp.embDomain_injective _).injOn
    (fun a ha => ?_) (fun b hb out => ?_) fun a _ => ?_
  · rw [Finset.mem_coe, mem_terms] at ha ⊢
    rwa [index_inclusion]
  · rw [MvPowerSeries.coeff_rename_eq_zero, zero_mul]
    rintro ⟨a, rfl⟩
    rw [← Finsupp.embDomain_eq_mapDomain] at hb out
    refine out ⟨a, ?_, rfl⟩
    rw [mem_terms, index_inclusion] at hb
    exact Finset.mem_coe.mpr ((mem_terms hs n a).mpr hb)
  · rw [MvPowerSeries.coeff_embDomain_rename, index_inclusion]

theorem polynomial_of_finite {F : RowRing S} (s : Finset (S →₀ ℕ))
    (out : ∀ a, a ∉ s → MvPowerSeries.coeff a F = 0) : ∃ N : MvPolynomial S K, (N : RowRing S) = F := by
  refine ⟨∑ a ∈ s, monomial a (MvPowerSeries.coeff a F), MvPowerSeries.ext fun a => ?_⟩
  rw [coeff_coe, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (out a h).symm

theorem polynomial_of_widen (h : S ⊆ U) {F : RowRing S} {A : MvPolynomial U K}
    (e : MvPowerSeries.rename (inclusion h) F = (A : RowRing U)) :
    ∃ N : MvPolynomial S K, (N : RowRing S) = F := by
  refine polynomial_of_finite (A.support.preimage _ (Finsupp.embDomain_injective (inclusion h)).injOn)
    fun a ha => ?_
  rw [Finset.mem_preimage, notMem_support_iff] at ha
  rw [← MvPowerSeries.coeff_embDomain_rename (inclusion h) F a, e, coeff_coe, ha]

end Widen

theorem total_apply (hs : PrimeSet S) (B : Vectors S) (L : Labels) (sub : B.support ⊆ L) :
    total hs B = action hs fun j : L => B j.val := by
  change (∑ Θ ∈ B.support, operateRow hs (B Θ) (basisSeed Θ)) = _
  rw [action, Finset.sum_coe_sort L fun Θ => operateRow hs (B Θ) (basisSeed Θ)]
  refine Finset.sum_subset sub fun Θ _ h => ?_
  rw [Finsupp.notMem_support_iff.mp h]
  exact map_zero (operatorSeries hs (basisSeed Θ))

/-- A series `∑_Θ C_Θ(V) Θ`, `C_Θ` power series over `S`, that satisfies an equation over `T ⊆ S`, has every
`C_Θ` of the form `N/D`, `D(0) = 1`, `D` in the variables of `T`. -/
theorem symbol_of_equation (hs : PrimeSet S) (hT : PrimeSet T) (sub : T ⊆ S) (C : Vectors S)
    (eq : total hs C ∈ family hT) : C ∈ Symbols S T := by
  obtain ⟨zero, P, hP, mem⟩ := eq
  obtain ⟨D₀, L₀, hD₀, expand⟩ := finiteExpression mem
  let U := S ∪ D₀
  have hU : PrimeSet U := primeUnion hs hD₀
  have h : S ⊆ U := Finset.subset_union_left
  obtain ⟨A, hA⟩ := expand U (L₀ ∪ C.support) hU Finset.subset_union_right Finset.subset_union_left
  let P' : MvPolynomial S K := widen sub P
  have left : applyOp T P (total hs C) =
      action hU fun j : (L₀ ∪ C.support : Labels) =>
        MvPowerSeries.rename (inclusion h) ((P' : RowRing S) * C j.val) := by
    rw [← widenAction hT hs sub P zero, ← operateRow_polynomial hs _ zero,
      total_apply hs C _ Finset.subset_union_right, action, action]
    change rowMap hs (P' : RowRing S) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [operate_widen hs hU h _ (basisZero _), ← operateRow_polynomial_mul,
      ← operateRow_polynomial hs _ (operateRow_zeroCoeff _ _ _)]
    rfl
  have right : expression U (L₀ ∪ C.support) A =
      action hU fun j : (L₀ ∪ C.support : Labels) => (A j : RowRing U) := by
    rw [expression, action]
    exact Finset.sum_congr rfl fun j _ => (operateRow_polynomial hU _ (basisZero _)).symm
  have same := I4Base.PrimitiveSeeds.action_injective hU (left.symm.trans (hA.trans right))
  intro Θ
  by_cases hΘ : C Θ = 0
  · exact ⟨1, 0, map_one _, by simp, by rw [hΘ]; simp⟩
  obtain ⟨N, hN⟩ := polynomial_of_widen h
    (congrFun same ⟨Θ, Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hΘ)⟩)
  refine ⟨MvPolynomial.C (constantCoeff P)⁻¹ * P', MvPolynomial.C (constantCoeff P)⁻¹ * N, ?_, fun x hx => ?_, ?_⟩
  · rw [map_mul, constantCoeff_C, show constantCoeff P' = constantCoeff P from constantCoeff_rename _ _,
      inv_mul_cancel₀ hP]
  · rcases Finset.mem_union.mp (vars_mul _ _ hx) with h | h
    · rw [vars_C] at h
      exact absurd h (Finset.notMem_empty _)
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact y.property
  · rw [coe_mul, coe_mul, hN, mul_assoc]

theorem applyOp_seedSpace (hs : PrimeSet S) (N : MvPolynomial S K) {f : Series} (hf : f ∈ seedSpace) :
    applyOp S N f ∈ seedSpace :=
  Submodule.sum_mem _ fun a _ => seedSpace.smul_mem _ (dilateMem (indexPos hs a) hf)

/-- Conversely `F_B` satisfies an equation over `T`. -/
theorem equation_of_symbol (hs : PrimeSet S) (hT : PrimeSet T) (sub : T ⊆ S) (B : Symbols S T) :
    toSeries hs T B ∈ family hT := by
  rw [toSeries_action]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨D, N, one, vars, eq⟩ := B.2 j.val
  obtain ⟨D', rfl⟩ := exists_rename_eq_of_vars_subset_range D (includePrime sub) (inclusion sub).injective
    fun x hx => ⟨⟨x.val, vars x hx⟩, rfl⟩
  refine ⟨operateRow_zeroCoeff _ _ _, D', ?_, ?_⟩
  · rw [← constantCoeff_rename (includePrime sub) D', one]
    exact one_ne_zero
  · rw [← widenAction hT hs sub D' (operateRow_zeroCoeff _ _ _)]
    change applyOp S (rename (includePrime sub) D') _ ∈ seedSpace
    rw [operateRow_polynomial_mul, eq, operateRow_polynomial hs _ (basisZero _)]
    exact applyOp_seedSpace hs N (seedMem _)

/-! ### `𝒬_T` and fact (F1) -/

/-- `𝒬_T`: the classes `F_B + K(z)`, `B` with denominators in the variables of `T` and seeds of conductor
supported on `S`. -/
def ClassesOn (hs : PrimeSet S) (T : Alphabet) : Submodule K Classes :=
  ((Conductors S).comap (Symbols S T).subtype).map (cl ∘ₗ toSeries hs T)

theorem mem_classesOn {hs : PrimeSet S} {T : Alphabet} {c : Classes} :
    c ∈ ClassesOn hs T ↔ ∃ B : Symbols S T, B.1 ∈ Conductors S ∧ cl (toSeries hs T B) = c := Iff.rfl

theorem classesOn_mono (hs : PrimeSet S) {T T' : Alphabet} (h : T' ⊆ T) : ClassesOn hs T' ≤ ClassesOn hs T := by
  rintro _ ⟨B, hB, rfl⟩
  refine ⟨⟨B.1, fun Θ => ?_⟩, hB, rfl⟩
  obtain ⟨D, N, one, vars, eq⟩ := B.2 Θ
  exact ⟨D, N, one, fun x hx => h (vars x hx), eq⟩

/-- **Section 5.1, (F1), first part.** `Δ_ξ 𝒬_T ⊆ 𝒬_{T'}` for `ξ ∈ Γ`, where `Δ_ξ = g_ξ - 1` and
`T' = T \ {p}`. Uses: none.
Difference: only `p ∈ S` is used, not `p ∈ T`. The proof is not the printed one: the equation of the increment
over `T'` comes from elimination (`ArticleI.dropPrime`), and its seed expansion over `S` from the
decomposition of `B` according to the residue of `s` modulo the order of `ξ`. The sentence on the form of the
denominators (divisors of products of twists of `D₀`) is not stated; `increment_high` is the one before it. -/
theorem increment_mem (hp : p.Prime) (hs : PrimeSet S) (sub : T ⊆ S) (pS : p ∈ S) (g : Rot p) {c : Classes}
    (hc : c ∈ ClassesOn hs T) : rotateClass g c - c ∈ ClassesOn hs (T.erase p) := by
  have hT : PrimeSet T := fun q hq => hs q (sub hq)
  obtain ⟨B, hB, rfl⟩ := mem_classesOn.mp hc
  have sol := (familyIff hT _).mp (equation_of_symbol hs hT sub B)
  have eq := (familyIff (smallerAlphabet hT p) _).mpr (dropPrime hp sol g)
  have form : toSeries hs T B ∈ formal hs := ⟨B.1, hB, rfl⟩
  obtain ⟨C, hC, e⟩ := Submodule.mem_map.mp (increment_formal hp hs pS form g)
  rw [← e] at eq
  refine ⟨⟨C, symbol_of_equation hs _ ((Finset.erase_subset _ _).trans sub) C eq⟩, hC, ?_⟩
  change cl (total hs C) = _
  rw [e, increment, map_sub]
  rfl

/-- **Section 5.1, (F1), second part.** `𝒬_T` is stable under `Γ`; for `T' = T \ {p}` in the place of `T` this is
the printed statement that `𝒬_{T'}` is stable under `Γ`. Uses: none. -/
theorem rotate_mem (hp : p.Prime) (hs : PrimeSet S) (sub : T ⊆ S) (pS : p ∈ S) (g : Rot p) {c : Classes}
    (hc : c ∈ ClassesOn hs T) : rotateClass g c ∈ ClassesOn hs T := by
  rw [← sub_add_cancel (rotateClass g c) c]
  exact add_mem (classesOn_mono hs (Finset.erase_subset _ _) (increment_mem hp hs sub pS g hc)) hc

/-! ### Lemma 5.8 inside `𝒬_T / I_p` -/

instance classesGroup (hs : PrimeSet S) (T : Alphabet) : AddCommGroup (ClassesOn hs T) :=
  Submodule.addCommGroup _

instance classesModule (hs : PrimeSet S) (T : Alphabet) : Module K (ClassesOn hs T) := Submodule.module _

/-- `I_p`: the classes of `𝒬_T` fixed by `Γ`. -/
def FixedOn (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : Submodule K (ClassesOn hs T) where
  carrier := {c | ∀ g : Rot p, rotateClass g c.1 = c.1}
  zero_mem' g := map_zero _
  add_mem' ha hb g := by
    rw [Submodule.coe_add, map_add, ha g, hb g]
  smul_mem' k _ hc g := by
    rw [Submodule.coe_smul, map_smul, hc g]

/-- `𝒬_T / I_p`. -/
def QuotientOn (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : Type := ClassesOn hs T ⧸ FixedOn hs T p

instance quotientGroup (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : AddCommGroup (QuotientOn hs T p) :=
  Submodule.Quotient.addCommGroup (FixedOn hs T p)

instance quotientModule (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : Module K (QuotientOn hs T p) :=
  Submodule.Quotient.module (FixedOn hs T p)

/-- The class in `𝒬_T / I_p`. -/
def toQuotient (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : ClassesOn hs T →ₗ[K] QuotientOn hs T p :=
  (FixedOn hs T p).mkQ

theorem toQuotient_surjective (hs : PrimeSet S) (T : Alphabet) (p : ℕ) :
    Function.Surjective (toQuotient hs T p) := (FixedOn hs T p).mkQ_surjective

theorem rotateClass_mul (g h : Rot p) (c : Classes) :
    rotateClass (g * h) c = rotateClass g (rotateClass h c) := by
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective rational c
  exact congrArg rational.mkQ (rotateMul g h f)

/-- The action of `g_ξ` on `𝒬_T`, by (F1). -/
def act (hp : p.Prime) (hs : PrimeSet S) (sub : T ⊆ S) (pS : p ∈ S) (g : Rot p) :
    ClassesOn hs T →ₗ[K] ClassesOn hs T :=
  (rotateClass g).restrict fun _ hc => rotate_mem hp hs sub pS g hc

/-- The action of `g_ξ` on `𝒬_T / I_p`. -/
def actQuotient (hp : p.Prime) (hs : PrimeSet S) (sub : T ⊆ S) (pS : p ∈ S) (g : Rot p) :
    QuotientOn hs T p →ₗ[K] QuotientOn hs T p :=
  (FixedOn hs T p).mapQ (FixedOn hs T p) (act hp hs sub pS g) fun c hc h => by
    change rotateClass h (rotateClass g c.1) = rotateClass g c.1
    rw [← rotateClass_mul, mul_comm, rotateClass_mul, hc h]

/-- The map of `𝒬_T / I_p` to the series modulo the series whose class is fixed by `Γ`. -/
def intoMoving (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : QuotientOn hs T p →ₗ[K] Moving p :=
  (FixedOn hs T p).liftQ ((rational.liftQ (mobile p) fun f hf =>
    (Submodule.Quotient.mk_eq_zero (fixedMod p)).mpr (rationalFixed p hf)) ∘ₗ (ClassesOn hs T).subtype) (by
      rintro ⟨c, hc⟩ h
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective rational c
      exact (kernel_iff p f).mpr h)

theorem intoMoving_mk (hs : PrimeSet S) (T : Alphabet) (p : ℕ) (f : Series) (hf : cl f ∈ ClassesOn hs T) :
    intoMoving hs T p (toQuotient hs T p ⟨cl f, hf⟩) = mobile p f := rfl

theorem intoMoving_injective (hs : PrimeSet S) (T : Alphabet) (p : ℕ) : Function.Injective (intoMoving hs T p) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  obtain ⟨⟨c, hc⟩, rfl⟩ := toQuotient_surjective hs T p x
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective rational c
  exact (Submodule.Quotient.mk_eq_zero (FixedOn hs T p)).mpr ((kernel_iff p f).mp hx)

theorem intoMoving_act (hp : p.Prime) (hs : PrimeSet S) (sub : T ⊆ S) (pS : p ∈ S) (g : Rot p)
    (x : QuotientOn hs T p) : intoMoving hs T p (actQuotient hp hs sub pS g x) = rotations p g (intoMoving hs T p x) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := toQuotient_surjective hs T p x
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective rational c
  rfl

/-- **Lemma 5.8 (`rotcopies`)**, inside `𝒬_T / I_p`. Let `p ∈ T ⊆ S` and let `V` be a finite-dimensional subspace
of `𝒬_T / I_p`. For any `k ≥ 1` there are `g₁ = 1, g₂, …, g_k ∈ Γ` for which the sum of the subspaces `g_i V` of
`𝒬_T / I_p` is direct. Uses: none. -/
theorem rotated_copies_inside (hp : p.Prime) (hs : PrimeSet S) (sub : T ⊆ S) (pT : p ∈ T)
    (V : Submodule K (QuotientOn hs T p)) [FiniteDimensional K V] {k : ℕ} (hk : 0 < k) :
    ∃ g : Fin k → Rot p, g ⟨0, hk⟩ = 1 ∧
      iSupIndep fun j => V.map (actQuotient hp hs sub (sub pT) (g j)) := by
  have fin : FiniteDimensional K (V.map (intoMoving hs T p)) := inferInstance
  obtain ⟨g, one, ind⟩ := rotated_copies hp hs (V.map (intoMoving hs T p)) (fun v hv => by
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.mp hv
    obtain ⟨⟨c, hc⟩, rfl⟩ := toQuotient_surjective hs T p x
    obtain ⟨B, -, rfl⟩ := mem_classesOn.mp hc
    refine ⟨toSeries hs T B, ?_, rfl⟩
    rw [toSeries_action]
    exact solutions hs (fun (_ : Unit) (j : (B.1.support : Labels)) => B.1 j.val)
      (fun _ j => symbol_regular B j.val) ()) hk
  refine ⟨g, one, fun j => ?_⟩
  have same (j : Fin k) : (V.map (actQuotient hp hs sub (sub pT) (g j))).map (intoMoving hs T p) =
      (V.map (intoMoving hs T p)).map (rotations p (g j)) := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (V.map ·) (LinearMap.ext fun x => intoMoving_act hp hs sub (sub pT) (g j) x)
  have h : Disjoint ((V.map (intoMoving hs T p)).map (rotations p (g j)))
      (⨆ i, ⨆ (_ : i ≠ j), (V.map (intoMoving hs T p)).map (rotations p (g i))) := ind j
  have e : (⨆ i, ⨆ (_ : i ≠ j), (V.map (intoMoving hs T p)).map (rotations p (g i))) =
      (⨆ i, ⨆ (_ : i ≠ j), V.map (actQuotient hp hs sub (sub pT) (g i))).map (intoMoving hs T p) := by
    simp only [Submodule.map_iSup, same]
  rw [e, ← same, Submodule.disjoint_def] at h
  rw [Submodule.disjoint_def]
  exact fun x h1 h2 => intoMoving_injective hs T p ((h _ (Submodule.mem_map_of_mem h1)
    (Submodule.mem_map_of_mem h2)).trans (map_zero _).symm)

/-! ### Facts (F2) and (F3) -/

/-- `D ↦ D|_{X_p = 0}`. -/
def restr (x : S) : MvPolynomial S K →ₐ[K] MvPolynomial S K := aeval fun i => if i = x then 0 else X i

theorem dvd_sub_restr (x : S) (D : MvPolynomial S K) : X x ∣ D - restr x D := by
  induction D using MvPolynomial.induction_on with
  | C a => rw [restr, algHom_C, algebraMap_eq, sub_self]; exact dvd_zero _
  | add P Q hP hQ =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hP hQ
  | mul_X P i hP =>
    rw [map_mul, show restr x (X i) = if i = x then 0 else X i from aeval_X _ _]
    split_ifs with h
    · rw [h, mul_zero, sub_zero]
      exact dvd_mul_left _ _
    · rw [← sub_mul]
      exact dvd_mul_of_dvd_left hP _

theorem restr_eq_one_iff (x : S) (D : MvPolynomial S K) : restr x D = 1 ↔ X x ∣ 1 - D := by
  constructor
  · intro h
    have := dvd_sub_restr x D
    rw [h] at this
    exact (dvd_sub_comm).mp this
  · rintro ⟨Q, hQ⟩
    have h := congrArg (restr x) hQ
    rw [map_sub, map_one, map_mul, show restr x (X x) = if x = x then 0 else X x from aeval_X _ _,
      ite_eq_left rfl, zero_mul] at h
    exact (sub_eq_zero.mp h).symm

theorem constant_restr (x : S) (D : MvPolynomial S K) : constantCoeff (restr x D) = constantCoeff D := by
  have h : (constantCoeff : MvPolynomial S K →+* K).comp (restr x).toRingHom = constantCoeff := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_
    · simp [restr]
    · change constantCoeff (restr x (X i)) = _
      rw [show restr x (X i) = if i = x then 0 else X i from aeval_X _ _]
      split_ifs <;> simp
  exact RingHom.congr_fun h D

theorem restr_of_dvd {x : S} {D E : MvPolynomial S K} (one : constantCoeff D = 1) (hE : restr x E = 1)
    (h : D ∣ E) : restr x D = 1 := by
  have unit : IsUnit (restr x D) := isUnit_of_dvd_one (hE ▸ map_dvd (restr x) h)
  obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp unit
  have v := constant_restr x D
  rw [hc, constantCoeff_C, one] at v
  rw [hc, v, C_1]

/-- Every fraction has a reduced representation normalized at the origin. -/
theorem exists_reduced {F : RowRing S} {D N : MvPolynomial S K} (one : constantCoeff D = 1)
    (eq : (D : RowRing S) * F = N) : ∃ D' N' : MvPolynomial S K, IsRelPrime D' N' ∧ constantCoeff D' = 1 ∧
      (D' : RowRing S) * F = N' ∧ D' ∣ D := by
  have nz : D ≠ 0 := by
    rintro rfl
    rw [map_zero] at one
    exact zero_ne_one one
  obtain ⟨a, b, c, rel, ha, hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors D nz N
  have ne : (c : RowRing S) ≠ 0 := fun z => nz (by
    rw [← ha, show c = 0 from coe_injective S K (z.trans (coe_zero (σ := S) (R := K)).symm), zero_mul])
  have clear : (a : RowRing S) * F = b := by
    refine mul_left_cancel₀ ne ?_
    rw [← mul_assoc, ← coe_mul, ha, eq, ← hb, coe_mul]
  have a0 : constantCoeff a ≠ 0 := by
    intro z
    rw [← ha, map_mul, z, mul_zero] at one
    exact zero_ne_one one
  have unit : IsUnit (MvPolynomial.C (constantCoeff a)⁻¹ : MvPolynomial S K) :=
    (isUnit_iff_ne_zero.mpr (inv_ne_zero a0)).map MvPolynomial.C
  refine ⟨MvPolynomial.C (constantCoeff a)⁻¹ * a, MvPolynomial.C (constantCoeff a)⁻¹ * b,
    (isRelPrime_mul_unit_left unit).mpr rel, ?_, ?_, ?_⟩
  · rw [map_mul, constantCoeff_C, inv_mul_cancel₀ a0]
  · rw [coe_mul, coe_mul, mul_assoc, clear]
  · exact (unit.mul_left_dvd).mpr (Dvd.intro_left c ha)

theorem apply_symbol (hs : PrimeSet S) (B : Symbols S T) (P : MvPolynomial S K) :
    applyOp S P (toSeries hs T B) = action hs fun j : (B.1.support : Labels) => (P : RowRing S) * B.1 j.val := by
  rw [toSeries_action, ← operateRow_polynomial hs _ (action_zero hs _), action, action]
  change rowMap hs (P : RowRing S) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← operateRow_polynomial_mul, ← operateRow_polynomial hs _ (operateRow_zeroCoeff _ _ _)]
  rfl

theorem expression_action (hs : PrimeSet S) {L : Labels} (A : L → MvPolynomial S K) :
    expression S L A = action hs fun j => (A j : RowRing S) := by
  rw [expression, action]
  exact Finset.sum_congr rfl fun j _ => (operateRow_polynomial hs _ (basisZero _)).symm

/-- Fixed classes have reduced denominators equal to `1` at `X_p = 0`. -/
theorem restr_of_fixed (hs : PrimeSet S) (x : S) (B : Symbols S T) (fix : toSeries hs T B ∈ fixedMod x.val)
    (Θ : Option Label) {D N : MvPolynomial S K} (red : IsRelPrime D N) (one : constantCoeff D = 1)
    (eq : (D : RowRing S) * B.1 Θ = N) : restr x D = 1 := by
  by_cases hΘ : B.1 Θ = 0
  · rw [hΘ, mul_zero] at eq
    have zero : N = 0 := coe_injective S K (eq.symm.trans (coe_zero (σ := S) (R := K)).symm)
    rw [zero] at red
    exact restr_of_dvd one (map_one _) (red dvd_rfl (dvd_zero D)).dvd
  let L : Labels := B.1.support
  choose d n hd _ hn using B.2
  let P : MvPolynomial S K := ∏ j : L, d j.val
  let A (j : L) : MvPolynomial S K := (∏ i ∈ Finset.univ.erase j, d i.val) * n j.val
  have hP : constantCoeff P = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ => hd j.val
  have nz : P ≠ 0 := by
    intro z
    rw [z, map_zero] at hP
    exact zero_ne_one hP
  have clear (j : L) : (P : RowRing S) * B.1 j.val = A j := by
    rw [show P = (∏ i ∈ Finset.univ.erase j, d i.val) * d j.val from
      (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).symm, coe_mul, coe_mul, mul_assoc, hn]
  have system : applyOp S P (toSeries hs T B) = expression S L A := by
    rw [apply_symbol, expression_action hs]
    exact congrArg (action hs) (funext clear)
  have zero : PowerSeries.constantCoeff (toSeries hs T B) = 0 := by
    rw [toSeries_action]
    exact action_zero hs _
  obtain ⟨E, M, -, hE, e, -⟩ := simultaneousSections hs x nz (ι := Unit) (A := fun _ => A)
    (f := fun _ => toSeries hs T B) (fun _ => zero) (fun _ => system) fun _ => fix
  have row := e ()
  rw [apply_symbol, expression_action hs] at row
  have cleared := congrFun (I4Base.PrimitiveSeeds.action_injective hs row)
    ⟨Θ, Finsupp.mem_support_iff.mpr hΘ⟩
  exact restr_of_dvd one ((restr_eq_one_iff x E).mpr hE) ((BetaI.Symbols.clears_iff eq red).mp ⟨_, cleared⟩)

/-- The `X_p`-section of index `n` of `F`: the coefficient of `X_p^n`, a series in the other variables. -/
def sectionOf (x : S) (n : ℕ) (F : RowRing S) : RowRing S :=
  fun e => if e x = 0 then MvPowerSeries.coeff (e + Finsupp.single x n) F else 0

theorem coeff_section (x : S) (n : ℕ) (F : RowRing S) (e : S →₀ ℕ) : MvPowerSeries.coeff e (sectionOf x n F) =
    if e x = 0 then MvPowerSeries.coeff (e + Finsupp.single x n) F else 0 := rfl

/-- If a denominator is `1` at `X_p = 0`, every section is polynomial. -/
theorem section_of_restr {x : S} {F : RowRing S} {D N : MvPolynomial S K} (eq : (D : RowRing S) * F = N)
    (h : restr x D = 1) (n : ℕ) : ∃ M : MvPolynomial S K, (M : RowRing S) = sectionOf x n F := by
  obtain ⟨Q, hQ⟩ := (restr_eq_one_iff x D).mp h
  let G := ∑ j ∈ Finset.range (n + 1), (X x * Q) ^ j
  have hG : G * D = 1 - (X x * Q) ^ (n + 1) := by
    rw [show D = 1 - X x * Q by rw [← hQ, sub_sub_cancel]]
    exact geom_sum_mul_neg _ _
  have split : ((X x : MvPolynomial S K) ^ (n + 1) * Q ^ (n + 1) : MvPolynomial S K) * F =
      F - ((G * N : MvPolynomial S K) : RowRing S) := by
    have sub : ((1 - (X x * Q) ^ (n + 1) : MvPolynomial S K) : RowRing S) =
        1 - (((X x * Q) ^ (n + 1) : MvPolynomial S K) : RowRing S) :=
      (map_sub (coeToMvPowerSeries.ringHom (σ := S) (R := K)) _ _).trans (by rw [map_one]; rfl)
    rw [coe_mul G N, ← eq, ← mul_assoc, ← coe_mul G D, hG, ← mul_pow, sub]
    ring
  have small (e : S →₀ ℕ) (he : e x < n + 1) : MvPowerSeries.coeff e F = (G * N).coeff e := by
    have dvd : (MvPowerSeries.X x : RowRing S) ^ (n + 1) ∣ F - ((G * N : MvPolynomial S K) : RowRing S) := by
      rw [← split, coe_mul, coe_pow, coe_X, mul_assoc]
      exact dvd_mul_right _ _
    have z := MvPowerSeries.X_pow_dvd_iff.mp dvd e he
    rw [map_sub, sub_eq_zero, coeff_coe] at z
    exact z
  refine polynomial_of_finite ((G * N).support.preimage (· + Finsupp.single x n)
    (add_left_injective _).injOn) fun e he => ?_
  rw [Finset.mem_preimage, notMem_support_iff] at he
  rw [coeff_section]
  split_ifs with h0
  · rw [small _ (by rw [Finsupp.add_apply, Finsupp.single_eq_same, h0]; omega), he]
  · rfl

/-- If the sections of index less than `n` are polynomial, `F` is a polynomial up to terms of degree at least
`n` in `X_p`. -/
theorem truncate {x : S} {F : RowRing S} (h : ∀ n, ∃ M : MvPolynomial S K, (M : RowRing S) = sectionOf x n F)
    (n : ℕ) : ∃ M : MvPolynomial S K, ∀ e, e x < n → MvPowerSeries.coeff e F = M.coeff e := by
  choose M hM using h
  let low : RowRing S := fun e => if e x < n then MvPowerSeries.coeff e F else 0
  have value (e : S →₀ ℕ) : MvPowerSeries.coeff e low = if e x < n then MvPowerSeries.coeff e F else 0 := rfl
  obtain ⟨N, hN⟩ := polynomial_of_finite (F := low)
    ((Finset.range n).biUnion fun j => (M j).support.image (· + Finsupp.single x j)) fun e he => by
      rw [value]
      split_ifs with lt
      · let e' := e - Finsupp.single x (e x)
        have back : e' + Finsupp.single x (e x) = e :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
        have zero : e' x = 0 := by
          change (e - Finsupp.single x (e x)) x = 0
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.sub_self]
        have c := coeff_section x (e x) F e'
        rw [ite_eq_left zero, back, ← hM, coeff_coe] at c
        rw [← c]
        by_contra ne
        exact he (Finset.mem_biUnion.mpr ⟨e x, Finset.mem_range.mpr lt,
          Finset.mem_image.mpr ⟨e', mem_support_iff.mpr ne, back⟩⟩)
      · rfl
  refine ⟨N, fun e he => ?_⟩
  rw [← coeff_coe, hN, value, ite_eq_left he]

/-- **Section 5.1, (F1), third sentence, first half**: for `ξ^{p^n} = 1` only the sections of index `a < n`
contribute to the increment. If the sections of index less than `n` of a row `R` of power series vanish, then
`Δ_ξ (R(V) Θ) = 0`. Uses: none. -/
theorem increment_high (hs : PrimeSet S) (x : S) {R : RowRing S} {n : ℕ}
    (high : ∀ e : S →₀ ℕ, e x < n → MvPowerSeries.coeff e R = 0) (Θ : Option Label) {g : Rot x.val}
    (root : rootVal x.val g ^ x.val ^ n = 1) : increment (operateRow hs R (basisSeed Θ)) g = 0 := by
  refine PowerSeries.ext fun m => ?_
  rw [coeff_increment, map_zero]
  by_cases d : x.val ^ n ∣ m
  · obtain ⟨t, rfl⟩ := d
    rw [pow_mul, root, one_pow, sub_self, zero_mul]
  · rw [operateRow_read hs _ (basisZero Θ), Finset.sum_eq_zero, mul_zero]
    intro a _
    by_cases lt : a x < n
    · rw [high a lt, zero_mul]
    · have nd : ¬ index S a ∣ m := fun t => d ((((pow_dvd_pow _ (not_lt.mp lt)).trans
        (Finset.dvd_prod_of_mem (fun q : S => q.val ^ a q) (Finset.mem_univ x)))).trans t)
      rw [V, PowerSeries.coeff_mk, ite_eq_right nd, mul_zero]

/-- A row with polynomial sections gives rational increments. -/
theorem fixed_of_sections (hs : PrimeSet S) (x : S) {F : RowRing S}
    (h : ∀ n, ∃ M : MvPolynomial S K, (M : RowRing S) = sectionOf x n F) (Θ : Option Label) :
    operateRow hs F (basisSeed Θ) ∈ fixedMod x.val := by
  intro g
  obtain ⟨n, hn⟩ := g.property
  obtain ⟨M, hM⟩ := truncate h n
  have root : rootVal x.val g ^ x.val ^ n = 1 := by
    change g.val.val ^ x.val ^ n = 1
    rw [← Units.val_pow_eq_pow_val, hn]
    rfl
  let R : RowRing S := F - (M : RowRing S)
  have zero : increment (operateRow hs R (basisSeed Θ)) g = 0 :=
    increment_high hs x (fun e lt => by rw [map_sub, hM e lt, coeff_coe, sub_self]) Θ root
  have rat : operateRow hs (M : RowRing S) (basisSeed Θ) ∈ rational := by
    rw [operateRow_polynomial hs _ (basisZero Θ)]
    obtain ⟨-, N, D, r, -⟩ := seedSpaceAllowed (applyOp_seedSpace hs M (seedMem Θ))
    exact ⟨N, D, r⟩
  have split : operateRow hs F (basisSeed Θ) =
      operateRow hs R (basisSeed Θ) + operateRow hs (M : RowRing S) (basisSeed Θ) := by
    have := map_add (operatorSeries hs (basisSeed Θ)) R (M : RowRing S)
    rw [sub_add_cancel] at this
    exact this
  rw [split, map_add, add_sub_add_comm]
  refine rational.add_mem ?_ (rational.sub_mem (rotateRational g rat) rat)
  change increment _ g ∈ rational
  rw [zero]
  exact rational.zero_mem

/-- **Section 5.1, (F2).** Let `p ∈ S` and let `B` be a vector of fractions with denominators in the variables of
`T`. The class of `B` is fixed by `Γ` exactly when every `X_p`-section of every entry is polynomial, and
exactly when each reduced denominator, normalized at the origin, is `1` at `X_p = 0`; such a reduced
denominator exists for every entry. Uses: none.
Difference: `T ⊆ S`, `p ∈ T` and the condition on the conductors are not needed. -/
theorem fixed_iff (hs : PrimeSet S) (x : S) (B : Symbols S T) :
    ((∀ g : Rot x.val, rotateClass g (cl (toSeries hs T B)) = cl (toSeries hs T B)) ↔
      ∀ Θ n, ∃ M : MvPolynomial S K, (M : RowRing S) = sectionOf x n (B.1 Θ)) ∧
    ((∀ g : Rot x.val, rotateClass g (cl (toSeries hs T B)) = cl (toSeries hs T B)) ↔
      ∀ Θ (D N : MvPolynomial S K), IsRelPrime D N → constantCoeff D = 1 →
        (D : RowRing S) * B.1 Θ = N → restr x D = 1) ∧
    ∀ Θ, ∃ D N : MvPolynomial S K, IsRelPrime D N ∧ constantCoeff D = 1 ∧ (D : RowRing S) * B.1 Θ = N := by
  have exist (Θ : Option Label) : ∃ D N : MvPolynomial S K, IsRelPrime D N ∧ constantCoeff D = 1 ∧
      (D : RowRing S) * B.1 Θ = N := by
    obtain ⟨D, N, one, -, eq⟩ := B.2 Θ
    obtain ⟨D', N', rel, one', eq', -⟩ := exists_reduced one eq
    exact ⟨D', N', rel, one', eq'⟩
  have fixed : (∀ g : Rot x.val, rotateClass g (cl (toSeries hs T B)) = cl (toSeries hs T B)) ↔
      toSeries hs T B ∈ fixedMod x.val := forall_congr' fun g => Submodule.Quotient.eq rational
  have a (h : toSeries hs T B ∈ fixedMod x.val) (Θ) (D N : MvPolynomial S K) (rel : IsRelPrime D N)
      (one : constantCoeff D = 1) (eq : (D : RowRing S) * B.1 Θ = N) : restr x D = 1 :=
    restr_of_fixed hs x B h Θ rel one eq
  have b (h : ∀ Θ (D N : MvPolynomial S K), IsRelPrime D N → constantCoeff D = 1 →
      (D : RowRing S) * B.1 Θ = N → restr x D = 1) (Θ) (n : ℕ) :
      ∃ M : MvPolynomial S K, (M : RowRing S) = sectionOf x n (B.1 Θ) := by
    obtain ⟨D, N, rel, one, eq⟩ := exist Θ
    exact section_of_restr eq (h Θ D N rel one eq) n
  have c (h : ∀ Θ n, ∃ M : MvPolynomial S K, (M : RowRing S) = sectionOf x n (B.1 Θ)) :
      toSeries hs T B ∈ fixedMod x.val := by
    rw [toSeries_action]
    exact Submodule.sum_mem _ fun j _ => fixed_of_sections hs x (h j.val) j.val
  exact ⟨fixed.trans ⟨fun h => b (a h), c⟩, fixed.trans ⟨a, fun h => c (b h)⟩, exist⟩

/-- **Section 5.1, (F3).** `I_p ∩ 𝒬_{T'} = 0`, `T' = T \ {p}`. Uses: none. -/
theorem fixed_inter (hs : PrimeSet S) (sub : T ⊆ S) (pS : p ∈ S) {c : Classes}
    (hc : c ∈ ClassesOn hs (T.erase p)) (fix : ∀ g : Rot p, rotateClass g c = c) : c = 0 := by
  obtain ⟨B, -, rfl⟩ := mem_classesOn.mp hc
  let x : S := ⟨p, pS⟩
  have inc : T.erase p ⊆ S := (Finset.erase_subset _ _).trans sub
  refine (Submodule.Quotient.mk_eq_zero rational).mpr ((rational_iff_polynomial hs _ B).mpr fun Θ => ?_)
  obtain ⟨D, N, one, vars, eq⟩ := B.2 Θ
  obtain ⟨D₀, rfl⟩ := exists_rename_eq_of_vars_subset_range D (includePrime inc) (inclusion inc).injective
    fun y hy => ⟨⟨y.val, vars y hy⟩, rfl⟩
  have nz : D₀ ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at one
    exact zero_ne_one one
  obtain ⟨D', N', rel, one', eq', dvd⟩ := exists_reduced one eq
  obtain ⟨Q, rfl, -⟩ := divisorDescent inc nz dvd
  have h := ((fixed_iff hs x B).2.1.mp fix) Θ _ N' rel one' eq'
  have same : (restr x).comp (rename (includePrime inc)) = rename (R := K) (includePrime inc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, rename_X, show restr x (X (includePrime inc i)) =
      if includePrime inc i = x then 0 else X (includePrime inc i) from aeval_X _ _, ite_eq_right]
    intro e
    exact (Finset.mem_erase.mp i.property).1 (congrArg (fun y : S => y.val) e)
  have v : restr x (widen inc Q) = widen inc Q := DFunLike.congr_fun same Q
  rw [v] at h
  rw [h, coe_one, one_mul] at eq'
  exact mem_polynomialRows.mpr ⟨N', eq'.symm⟩

end CandidateI.Printed.Invariants
