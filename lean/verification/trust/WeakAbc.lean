import PublishedSubspaceInterface
import trust.Interfaces

/-!
# The imported subspace statement implies a weak abc inequality

`CandidateTrust.ProviderStatement` (`EffectiveSubspace.Statement`, the statement proved by the
imported declaration `w546447.w765667`) is an effective subspace theorem: it bounds the height of
the exceptional subspace and gives an explicit height threshold. This module proves in Lean that
its case `K = ℚ`, `r = 2`, three forms `X, Y, X + Y`, implies a weak form of the abc conjecture
with a fixed exponent `weakAbcExponent`:

  `log (max a b) ≤ max 144 (B * (1 + log rad (a b (a + b))))` for coprime `a, b ≥ 1`,

so `a + b ≤ 2 max (e^144, (e rad(abc))^B)`. No inequality `c ≤ K rad(abc)^B` with fixed `K`, `B`
is known from the published literature. The imported statement is therefore much stronger than
the rational `p`-adic subspace theorem (`SubspaceInterface`), which is all that Article I uses.

Nothing here is used by the articles. The module is an audit of the imported statement.
-/

namespace CandidateTrust.WeakAbc
open ArticleI ArticleI.Manuscript NumberField Finset Matrix

/-- The radical of `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The exponent obtained from the imported statement at `r = 2`, `R = 3`, `t = 0`. -/
def weakAbcExponent : ℕ := effectiveRationalSingleBound 2 3 0

theorem logHeight_of_rep {I : Type} [Fintype I] [Nonempty I] {y : I → ℚ} (z : I → ℤ)
    (hz : z ≠ 0) (prim : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) (c : ℚ) (hc : c ≠ 0)
    (hy : ∀ i, y i = c * z i) :
    Height.logHeight y = Real.log (minimalTupleHeight z : ℕ) := by
  have yn : y ≠ 0 := by
    intro h
    apply hz
    funext i
    have e := hy i
    rw [h, Pi.zero_apply] at e
    rcases mul_eq_zero.mp e.symm with h1 | h1
    · exact absurd h1 hc
    · exact_mod_cast h1
  rw [rationalProjectiveHeight_log_eq y yn, rationalProjectiveHeight_eq ⟨hz, prim, c, hc, hy⟩]

theorem minimalTupleHeight_two (u v : ℤ) : minimalTupleHeight ![u, v] = max u.natAbs v.natAbs := by
  unfold minimalTupleHeight
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · apply max_le
    · exact Finset.le_sup (f := fun i => (![u, v] i).natAbs) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => (![u, v] i).natAbs) (Finset.mem_univ 1)

theorem prod_padicNorm_primeFactors {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, padicNorm p (n : ℚ) = (n : ℚ)⁻¹ := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  push_cast
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have := Fact.mk hp'
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), padicValRat.of_nat,
    Nat.factorization_def n hp', _root_.zpow_neg, _root_.zpow_natCast]

theorem absNorm_rationalPrimePlace {p : ℕ} (hp : p.Prime) :
    (rationalPrimePlace p hp).maximalIdeal.asIdeal.absNorm = p := by
  rw [rationalPrimePlace, FinitePlace.maximalIdeal_mk]
  change (Ideal.span {((p : ℕ) : 𝓞 ℚ)}).absNorm = p
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- The weak abc inequality from the rational form of the imported statement. -/
theorem weakAbc_of_effectiveRational (h : EffectiveRationalPrimePlaceTheorem)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    Real.log (max a b : ℕ) ≤
      max 144 ((weakAbcExponent : ℝ) * (1 + Real.log (rad (a * b * (a + b))))) := by
  classical
  set M : ℕ := max a b with hM
  set c : ℕ := a + b with hc
  set n : ℕ := a * b * c with hn
  by_contra hcon0
  have hcon := not_le.mp hcon0
  have h144 : (144 : ℝ) < Real.log (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hcon
  have hB : (weakAbcExponent : ℝ) * (1 + Real.log (rad n)) < Real.log (M : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hcon
  have n0 : n ≠ 0 := by positivity
  have M1 : 1 ≤ M := le_trans ha (le_max_left a b)
  have Mc : M ≤ c := max_le (Nat.le_add_right a b) (Nat.le_add_left b a)
  let S : Alphabet := n.primeFactors
  have hs : PrimeSet S := fun p hp => Nat.prime_of_mem_primeFactors hp
  let v : S ↪ FinitePlace ℚ :=
    ⟨fun p => rationalPrimePlace p.val (hs p.val p.property), rationalPrimePlace_injective S hs⟩
  let T : Finset (FinitePlace ℚ) := (univ : Finset S).map v
  let Lz : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]
  let L : Fin 3 → Fin 2 → ℚ := fun j k => (Lz j k : ℚ)
  let fI : InfinitePlace ℚ → Fin 2 → Fin 3 := fun _ => ![0, 1]
  let fF : FinitePlace ℚ → Fin 2 → Fin 3 := fun w => if w (c : ℚ) < 1 then ![2, 0] else ![0, 1]
  let z : Fin 2 → ℤ := ![(a : ℤ), (b : ℤ)]
  let x : Fin 2 → ℚ := fun i => ((z i : ℤ) : ℚ)
  have x0 : x 0 = a := by simp [x, z]
  have x1 : x 1 = b := by simp [x, z]
  -- primitivity and heights
  have prim : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1 := by
    intro k hk
    have h0 : k ∣ a := by simpa [z] using hk 0
    have h1 : k ∣ b := by simpa [z] using hk 1
    have h2 := Nat.dvd_gcd h0 h1
    rw [Nat.Coprime.gcd_eq_one hab] at h2
    exact Nat.dvd_one.mp h2
  have zn : z ≠ 0 := by
    intro e
    have := congrFun e 0
    simp [z] at this
    omega
  have xn : x ≠ 0 := by
    intro e
    have := congrFun e 0
    rw [x0] at this
    simp at this
    omega
  have hzM : minimalTupleHeight z = M := by
    simp only [z]
    rw [minimalTupleHeight_two]
    simp [hM]
  have hx : Height.logHeight x = Real.log (M : ℝ) := by
    rw [logHeight_of_rep (y := x) z zn prim 1 one_ne_zero (fun i => (one_mul _).symm), hzM]
  have Lz_le : ∀ j k, (Lz j k).natAbs ≤ 1 := by
    intro j k
    fin_cases j <;> fin_cases k <;> simp [Lz]
  have hLj (j : Fin 3) : Height.logHeight (Fin.cons (1 : ℚ) (L j) : Fin 3 → ℚ) ≤ 0 := by
    let w : Fin 3 → ℤ := Fin.cons 1 (Lz j)
    have wn : w ≠ 0 := by
      intro e
      have := congrFun e 0
      simp [w] at this
    have wp : ∀ k : ℕ, (∀ i, k ∣ (w i).natAbs) → k = 1 := by
      intro k hk
      have := hk 0
      simpa [w] using this
    have wy : ∀ i, (Fin.cons (1 : ℚ) (L j) : Fin 3 → ℚ) i = 1 * ((w i : ℤ) : ℚ) := by
      intro i
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [w, L]
    rw [logHeight_of_rep (y := (Fin.cons (1 : ℚ) (L j) : Fin 3 → ℚ)) w wn wp 1 one_ne_zero wy]
    apply Real.log_nonpos (by positivity)
    have : minimalTupleHeight w ≤ 1 := by
      unfold minimalTupleHeight
      apply Finset.sup_le
      intro i _
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [w]
      · simpa [w] using Lz_le j k
    exact_mod_cast this
  have hL : effectiveRationalListHeight L ≤ 0 := ciSup_le hLj
  -- linear independence of the selected pairs of forms
  have indep2 (u w : Fin 2 → ℚ) (hdet : u 0 * w 1 - u 1 * w 0 ≠ 0) :
      LinearIndependent ℚ ![u, w] := by
    rw [LinearIndependent.pair_iff]
    intro s t e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
    constructor
    · by_contra hs0
      apply hdet
      have : s * (u 0 * w 1 - u 1 * w 0) = 0 := by linear_combination w 1 * e0 - w 0 * e1
      exact (mul_eq_zero.mp this).resolve_left hs0
    · by_contra ht0
      apply hdet
      have : t * (u 0 * w 1 - u 1 * w 0) = 0 := by linear_combination u 0 * e1 - u 1 * e0
      exact (mul_eq_zero.mp this).resolve_left ht0
  have indepI : ∀ w, LinearIndependent ℚ (fun i => L (fI w i)) := by
    intro w
    have e : (fun i => L (fI w i)) = ![L 0, L 1] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact indep2 _ _ (by simp [L, Lz])
  have indepF : ∀ w ∈ T, LinearIndependent ℚ (fun i => L (fF w i)) := by
    intro w _
    by_cases hw : w (c : ℚ) < 1
    · have e : (fun i => L (fF w i)) = ![L 2, L 0] := by
        funext i
        fin_cases i <;> simp [fF, hw]
      rw [e]
      exact indep2 _ _ (by simp [L, Lz])
    · have e : (fun i => L (fF w i)) = ![L 0, L 1] := by
        funext i
        fin_cases i <;> simp [fF, hw]
      rw [e]
      exact indep2 _ _ (by simp [L, Lz])
  -- the archimedean factor
  have supI (w : InfinitePlace ℚ) : (⨆ j, w (x j)) = (M : ℝ) := by
    have e0 : w (x 0) = a := by rw [x0, Rat.infinitePlace_apply]; simp
    have e1 : w (x 1) = b := by rw [x1, Rat.infinitePlace_apply]; simp
    apply le_antisymm
    · apply ciSup_le
      intro i
      fin_cases i
      · show w (x 0) ≤ _
        rw [e0]
        exact_mod_cast le_max_left a b
      · show w (x 1) ≤ _
        rw [e1]
        exact_mod_cast le_max_right a b
    · rcases le_total a b with hle | hle
      · have : M = b := by rw [hM]; exact max_eq_right hle
        rw [this, ← e1]
        exact Finite.le_ciSup_of_le 1 le_rfl
      · have : M = a := by rw [hM]; exact max_eq_left hle
        rw [this, ← e0]
        exact Finite.le_ciSup_of_le 0 le_rfl
  have dl0 : L 0 ⬝ᵥ x = (a : ℚ) := by simp [dotProduct, Fin.sum_univ_two, L, Lz, x0, x1]
  have dl1 : L 1 ⬝ᵥ x = (b : ℚ) := by simp [dotProduct, Fin.sum_univ_two, L, Lz, x0, x1]
  have d2 : L 2 ⬝ᵥ x = (c : ℚ) := by simp [dotProduct, Fin.sum_univ_two, L, Lz, x0, x1, hc]
  have infPart : (∏ w : InfinitePlace ℚ, ∏ i : Fin 2,
      (w (L (fI w i) ⬝ᵥ x) / (⨆ j, w (x j))) ^ w.mult) = (a : ℝ) / M * ((b : ℝ) / M) := by
    rw [Fintype.prod_unique]
    simp only [rationalInfinitePlaceMultiplicity, pow_one, supI, Fin.prod_univ_two]
    have f0 : fI default 0 = 0 := rfl
    have f1 : fI default 1 = 1 := rfl
    rw [f0, f1, dl0, dl1, Rat.infinitePlace_apply, Rat.infinitePlace_apply]
    simp
  -- the non-archimedean factor
  have placeVal (p : S) (q : ℚ) : v p q = (padicNorm p.val q : ℝ) :=
    rationalPrimePlace_apply (hs p.val p.property) q
  have supF (w : FinitePlace ℚ) : (⨆ j, w (x j)) = 1 :=
    Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one w (integerGcdOfPrimitive z prim)
  have hnQ : (n : ℚ) = (a : ℚ) * b * c := by simp only [hn, Nat.cast_mul]
  have term (p : S) : ∏ i : Fin 2, v p (L (fF (v p) i) ⬝ᵥ x) / (⨆ j, v p (x j)) =
      ((padicNorm p.val (n : ℚ) : ℚ) : ℝ) := by
    have hp := hs p.val p.property
    have := Fact.mk hp
    rw [supF, Fin.prod_univ_two]
    simp only [div_one]
    by_cases hw : v p (c : ℚ) < 1
    · have pc : p.val ∣ c := by
        rw [placeVal] at hw
        exact (padicNorm.nat_lt_one_iff c).mp (by exact_mod_cast hw)
      have pa : ¬ p.val ∣ a := by
        intro h1
        have h2 : p.val ∣ b := (Nat.dvd_add_right h1).mp (hc ▸ pc)
        have h3 := Nat.dvd_gcd h1 h2
        rw [Nat.Coprime.gcd_eq_one hab] at h3
        exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
      have pb : ¬ p.val ∣ b := by
        intro h1
        have h2 : p.val ∣ a := (Nat.dvd_add_left h1).mp (hc ▸ pc)
        have h3 := Nat.dvd_gcd h2 h1
        rw [Nat.Coprime.gcd_eq_one hab] at h3
        exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
      have e0 : fF (v p) 0 = 2 := by simp [fF, hw]
      have e1 : fF (v p) 1 = 0 := by simp [fF, hw]
      rw [e0, e1, d2, dl0, placeVal, placeVal, hnQ, padicNorm.mul, padicNorm.mul,
        (padicNorm.nat_eq_one_iff a).mpr pa, (padicNorm.nat_eq_one_iff b).mpr pb]
      push_cast
      ring
    · have pc : ¬ p.val ∣ c := by
        intro h1
        apply hw
        rw [placeVal]
        exact_mod_cast (padicNorm.nat_lt_one_iff c).mpr h1
      have e0 : fF (v p) 0 = 0 := by simp [fF, hw]
      have e1 : fF (v p) 1 = 1 := by simp [fF, hw]
      rw [e0, e1, dl0, dl1, placeVal, placeVal, hnQ, padicNorm.mul, padicNorm.mul,
        (padicNorm.nat_eq_one_iff c).mpr pc]
      push_cast
      ring
  have finPart : (∏ w ∈ T, ∏ i : Fin 2, w (L (fF w i) ⬝ᵥ x) / (⨆ j, w (x j))) =
      ((n : ℝ))⁻¹ := by
    rw [Finset.prod_map]
    simp only [term]
    rw [Finset.prod_coe_sort S (fun p => ((padicNorm p (n : ℚ) : ℚ) : ℝ))]
    have e := congrArg (fun q : ℚ => (q : ℝ)) (prod_padicNorm_primeFactors n0)
    simp only [Rat.cast_prod, Rat.cast_inv, Rat.cast_natCast] at e
    exact e
  have hnR : (n : ℝ) = (a : ℝ) * b * c := by simp only [hn, Nat.cast_mul]
  -- the two hypotheses of the imported statement
  have small : effectiveRationalLeftHandSide L T fI fF x ≤
      Real.exp (-(((2 : ℕ) : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1)) * Height.logHeight x) := by
    have e3 : -(((2 : ℕ) : ℝ) + 1 / (((0 : ℕ) : ℝ) + 1)) = -3 := by norm_num
    rw [e3, hx, effectiveRationalLeftHandSide, infPart, finPart, hnR]
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast M1
    have hMc : (M : ℝ) ≤ c := by exact_mod_cast Mc
    have hexp : Real.exp (-3 * Real.log (M : ℝ)) = ((M : ℝ) ^ 3)⁻¹ := by
      rw [show -3 * Real.log (M : ℝ) = -Real.log ((M : ℝ) ^ 3) by
        rw [Real.log_pow]; push_cast; ring, Real.exp_neg, Real.exp_log (by positivity)]
    rw [hexp]
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hc' : (0 : ℝ) < c := by linarith
    have key : (a : ℝ) / M * ((b : ℝ) / M) * ((a : ℝ) * b * c)⁻¹ = ((M : ℝ) ^ 2 * c)⁻¹ := by
      field_simp
    rw [key]
    apply inv_anti₀ (by positivity)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left hMc (by positivity)
  have absT : ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) = Real.log (rad n : ℝ) := by
    rw [Finset.sum_map]
    simp only [v, Function.Embedding.coeFn_mk, absNorm_rationalPrimePlace]
    rw [Finset.sum_coe_sort S (fun p => Real.log (p : ℝ)), rad, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hs p hp).ne_zero
  have disc : Real.log |(discr ℚ : ℝ)| = 0 := by
    simp [Rat.numberField_discr]
  have large : (effectiveRationalSingleBound 2 3 0 : ℝ) * (1 + effectiveRationalListHeight L +
      Real.log |(discr ℚ : ℝ)| + ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ)) <
        Height.logHeight x := by
    rw [disc, absT, hx]
    calc (effectiveRationalSingleBound 2 3 0 : ℝ) *
          (1 + effectiveRationalListHeight L + 0 + Real.log (rad n : ℝ))
        ≤ (weakAbcExponent : ℝ) * (1 + Real.log (rad n : ℝ)) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ < Real.log (M : ℝ) := hB
  -- the conclusion: the only rational line orthogonal to `(a, b)` is spanned by `(b, -a)`
  obtain ⟨y, yn, yx, ybound⟩ := h 2 3 0 L T fI fF le_rfl indepI indepF x xn small large
  have yx' : y 0 * a + y 1 * b = 0 := by
    simpa [dotProduct, Fin.sum_univ_two, x0, x1] using yx
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  let lam : ℚ := y 0 / b
  have rep : ∀ i, y i = lam * ((![(b : ℤ), -(a : ℤ)] i : ℤ) : ℚ) := by
    intro i
    fin_cases i
    · show y 0 = y 0 / b * (((b : ℤ)) : ℚ)
      push_cast
      field_simp
    · show y 1 = y 0 / b * ((-(a : ℤ) : ℤ) : ℚ)
      push_cast
      field_simp
      linarith
  have lam0 : lam ≠ 0 := by
    intro h0
    apply yn
    funext i
    rw [rep i, h0, zero_mul, Pi.zero_apply]
  have zn' : (![(b : ℤ), -(a : ℤ)] : Fin 2 → ℤ) ≠ 0 := by
    intro e
    have := congrFun e 0
    simp at this
    omega
  have prim' : ∀ k : ℕ, (∀ i, k ∣ ((![(b : ℤ), -(a : ℤ)] i : ℤ)).natAbs) → k = 1 := by
    intro k hk
    have h0 : k ∣ b := by simpa using hk 0
    have h1 : k ∣ a := by simpa using hk 1
    have h2 := Nat.dvd_gcd h1 h0
    rw [Nat.Coprime.gcd_eq_one hab] at h2
    exact Nat.dvd_one.mp h2
  have hy : Height.logHeight y = Real.log (M : ℝ) := by
    rw [logHeight_of_rep (y := y) ![(b : ℤ), -(a : ℤ)] zn' prim' lam lam0 rep,
      minimalTupleHeight_two]
    have e : max (b : ℤ).natAbs (-(a : ℤ)).natAbs = M := by
      rw [hM, max_comm]
      simp
    rw [e]
  have final : Real.log (M : ℝ) ≤ 144 := by
    rw [← hy]
    refine le_trans ybound ?_
    norm_num
    linarith [hL]
  linarith

/-- The weak abc inequality from the imported statement itself. -/
theorem weakAbc_of_provider (h : ProviderStatement) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    Real.log (max a b : ℕ) ≤
      max 144 ((weakAbcExponent : ℝ) * (1 + Real.log (rad (a * b * (a + b))))) :=
  weakAbc_of_effectiveRational (overRationalsOfPublishedEffectiveSubspace h) a b ha hb hab

end CandidateTrust.WeakAbc

open CandidateTrust.WeakAbc in
