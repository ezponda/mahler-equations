import Core.Frozen
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.ZMod.Units

/-!
# The pole argument at the end of Lemma `mixed:diffgen` (Article II, Lemma 5.10)

`no_rational_solution`: over an algebraically closed field `C` of characteristic `ℓ`,
algebraic over `F_ℓ`, there is no `Z ∈ C(X)` with
`Z(X) = Σ_m P_m(X^m/(1-X^m)) + G(Z(X^q))`, where the sites `m` are distinct and indivisible by
`q` and `ℓ`, the `P_m` are zero or nonconstant, not all zero, and `G` is a nonconstant
polynomial over `C`. The proof is the printed one: a pole of `Z` at a point of order `h`
gives a pole at a `q`-th root of order `qh`, so `Z` has no pole in `C^×`, and then the pole of
the input at a primitive `m`-th root of unity, `m` the largest active site, is not cancelled.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open Polynomial II106

variable {𝕜 : Type} [Field 𝕜]

/-- The place of `C(X)` at the point `y`. -/
def placeAt (y : 𝕜) : IsDedekindDomain.HeightOneSpectrum 𝕜[X] where
  asIdeal := Ideal.span {X - C y}
  isPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero y)).mpr (prime_X_sub_C y)
  ne_bot := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero y

/-- `Z` is regular at `y`. -/
def Reg (y : 𝕜) (Z : RatFunc 𝕜) : Prop := (placeAt y).valuation (RatFunc 𝕜) Z ≤ 1

theorem reg_poly (y : 𝕜) (p : 𝕜[X]) : Reg y (rf p) :=
  (placeAt y).valuation_le_one p

theorem val_eq_one (y : 𝕜) (p : 𝕜[X]) (hp : p.eval y ≠ 0) :
    (placeAt y).valuation (RatFunc 𝕜) (rf p) = 1 := by
  refine le_antisymm (reg_poly y p) (not_lt.mp fun h => hp ?_)
  have := ((placeAt y).valuation_lt_one_iff_mem p).mp h
  exact dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp this)

theorem val_lt_one (y : 𝕜) (p : 𝕜[X]) (hp : p.eval y = 0) :
    (placeAt y).valuation (RatFunc 𝕜) (rf p) < 1 :=
  ((placeAt y).valuation_lt_one_iff_mem p).mpr
    (Ideal.mem_span_singleton.mpr (dvd_iff_isRoot.mpr hp))

theorem reg_add {y : 𝕜} {u v : RatFunc 𝕜} (hu : Reg y u) (hv : Reg y v) : Reg y (u + v) :=
  (Valuation.map_add _ _ _).trans (max_le hu hv)

theorem reg_sub {y : 𝕜} {u v : RatFunc 𝕜} (hu : Reg y u) (hv : Reg y v) : Reg y (u - v) :=
  (Valuation.map_sub _ _ _).trans (max_le hu hv)

theorem reg_mul {y : 𝕜} {u v : RatFunc 𝕜} (hu : Reg y u) (hv : Reg y v) : Reg y (u * v) := by
  unfold Reg
  rw [map_mul]
  exact mul_le_one' hu hv

theorem reg_sum {y : 𝕜} {M : Type} (s : Finset M) (f : M → RatFunc 𝕜) (h : ∀ i ∈ s, Reg y (f i)) :
    Reg y (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Reg]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact reg_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem rfC (c : 𝕜) : (rf (Polynomial.C c) : RatFunc 𝕜) = RatFunc.C c := RatFunc.algebraMap_C c

theorem reg_eval {y : 𝕜} {u : RatFunc 𝕜} (hu : Reg y u) (g : 𝕜[X]) :
    Reg y (g.eval₂ RatFunc.C u) := by
  induction g using Polynomial.induction_on' with
  | add p r hp hr => rw [eval₂_add]; exact reg_add hp hr
  | monomial n c =>
    rw [eval₂_monomial]
    refine reg_mul (rfC c ▸ reg_poly y _) ?_
    unfold Reg
    rw [map_pow]
    exact pow_le_one' hu n

/-- A nonconstant polynomial over `C` preserves poles. -/
theorem pole_eval {y : 𝕜} {u : RatFunc 𝕜} (hu : ¬ Reg y u) (g : 𝕜[X]) (hg : 1 ≤ g.natDegree) :
    ¬ Reg y (g.eval₂ RatFunc.C u) := by
  have hu' : 1 < (placeAt y).valuation (RatFunc 𝕜) u := not_le.mp hu
  suffices H : ∀ n, ∀ g : 𝕜[X], g.natDegree = n + 1 →
      1 < (placeAt y).valuation (RatFunc 𝕜) (g.eval₂ RatFunc.C u) from
    not_le.mpr (H (g.natDegree - 1) g (by omega))
  intro n
  induction n with
  | zero =>
    intro g hg
    have h1 : 1 < (placeAt y).valuation (RatFunc 𝕜) (g.divX.eval₂ RatFunc.C u * u) := by
      have hd : g.divX.natDegree = 0 := by rw [natDegree_divX_eq_natDegree_tsub_one, hg]
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp hd
      have hc0 : c ≠ 0 := by
        rintro rfl
        have := divX_mul_X_add g
        rw [← hc, C_0, zero_mul, zero_add] at this
        rw [← this, natDegree_C] at hg
        omega
      rw [← hc, eval₂_C, map_mul, ← rfC, val_eq_one y _ (by simpa using hc0), one_mul]
      exact hu'
    rw [← divX_mul_X_add g, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt (rfC (g.coeff 0) ▸ reg_poly y _) h1)]
    exact h1
  | succ n ih =>
    intro g hg
    have h1 : 1 < (placeAt y).valuation (RatFunc 𝕜) (g.divX.eval₂ RatFunc.C u * u) := by
      rw [map_mul]
      exact one_lt_mul'' (ih g.divX (by rw [natDegree_divX_eq_natDegree_tsub_one, hg]; rfl)) hu'
    rw [← divX_mul_X_add g, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
      Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt (rfC (g.coeff 0) ▸ reg_poly y _) h1)]
    exact h1

theorem reg_frac (y : 𝕜) (p d : 𝕜[X]) (hd : d.eval y ≠ 0) : Reg y (rf p / rf d) := by
  unfold Reg
  rw [map_div₀, val_eq_one y d hd, div_one]
  exact reg_poly y p

theorem pole_frac (y : 𝕜) (p d : 𝕜[X]) (hp : p.eval y ≠ 0) (hd0 : d ≠ 0) (hd : d.eval y = 0) :
    ¬ Reg y (rf p / rf d) := by
  unfold Reg
  rw [map_div₀, val_eq_one y p hp, not_le, one_div]
  have hne : (placeAt y).valuation (RatFunc 𝕜) (rf d) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero_iff _ (IsFractionRing.injective 𝕜[X] (RatFunc 𝕜))).mpr hd0
  exact (one_lt_inv₀ (zero_lt_iff.mpr hne)).mpr (val_lt_one y d hd)

theorem num_div_denom' (Z : RatFunc 𝕜) : rf Z.num / rf Z.denom = Z := RatFunc.num_div_denom Z

theorem pole_iff (y : 𝕜) (Z : RatFunc 𝕜) : ¬ Reg y Z ↔ Z.denom.eval y = 0 := by
  constructor
  · intro h
    by_contra hd
    exact h (num_div_denom' Z ▸ reg_frac y Z.num Z.denom hd)
  · intro h
    have hn : Z.num.eval y ≠ 0 := by
      intro h0
      obtain ⟨a, b, e⟩ := RatFunc.isCoprime_num_denom Z
      have := congrArg (Polynomial.eval y) e
      rw [eval_add, eval_mul, eval_mul, h0, h, mul_zero, mul_zero, add_zero, eval_one] at this
      exact zero_ne_one this
    have := pole_frac y Z.num Z.denom hn Z.denom_ne_zero h
    rwa [num_div_denom'] at this

theorem sig_reg_iff {q : ℕ} (hq : 0 < q) (y : 𝕜) (Z : RatFunc 𝕜) :
    ¬ Reg y (sig q Z) ↔ ¬ Reg (y ^ q) Z := by
  have ed : (Z.denom.comp (X ^ q)).eval y = Z.denom.eval (y ^ q) := by simp [eval_comp]
  have en : (Z.num.comp (X ^ q)).eval y = Z.num.eval (y ^ q) := by simp [eval_comp]
  constructor
  · intro h
    rw [pole_iff]
    by_contra hd
    exact h (reg_frac y _ _ (by rwa [ed]))
  · intro h
    have hd := (pole_iff _ _).mp h
    refine pole_frac y _ _ ?_ ?_ (by rw [ed, hd])
    · rw [en]
      intro h0
      obtain ⟨a, b, e⟩ := RatFunc.isCoprime_num_denom Z
      have := congrArg (Polynomial.eval (y ^ q)) e
      rw [eval_add, eval_mul, eval_mul, h0, hd, mul_zero, mul_zero, add_zero, eval_one] at this
      exact zero_ne_one this
    · rw [← expand_eq_comp_X_pow]
      exact (expand_ne_zero hq).mpr Z.denom_ne_zero

variable [IsAlgClosed 𝕜]

/-- A point of order `h` has a `q`-th root of order `qh`. -/
theorem root_of_order {q : ℕ} (hq : 0 < q) (unitq : (q : 𝕜) ≠ 0) (y : 𝕜) (hy : 0 < orderOf y) :
    ∃ z : 𝕜, z ^ q = y ∧ orderOf z = q * orderOf y := by
  set h := orderOf y with hh
  have prim : IsPrimitiveRoot y h := IsPrimitiveRoot.orderOf y
  have : NeZero h := ⟨hy.ne'⟩
  have hc : (h : 𝕜) ≠ 0 := (prim.neZero').out
  have hn : ((q * h : ℕ) : 𝕜) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero unitq hc
  have : NeZero ((q * h : ℕ) : 𝕜) := ⟨hn⟩
  have : NeZero (q * h) := ⟨(Nat.mul_pos hq hy).ne'⟩
  obtain ⟨ρ, hρ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕜 (q * h)
  have hρq : IsPrimitiveRoot (ρ ^ q) h := hρ.pow (Nat.mul_pos hq hy) rfl
  obtain ⟨a, -, ha⟩ := hρq.eq_pow_of_pow_eq_one prim.pow_eq_one
  have acop : a.Coprime h := (hρq.pow_iff_coprime hy a).mp (ha.symm ▸ prim)
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (Dvd.intro_left q rfl : h ∣ q * h)
    (ZMod.unitOfCoprime a acop)
  have ucop : (u : ZMod (q * h)).val.Coprime (q * h) := ZMod.val_coe_unit_coprime u
  have umod : (u : ZMod (q * h)).val ≡ a [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have := congrArg (fun v : (ZMod h)ˣ => (v : ZMod h)) hu
    simp only [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime] at this
    rw [← this, ZMod.cast_eq_val]
  refine ⟨ρ ^ (u : ZMod (q * h)).val, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, ← ha]
    exact pow_eq_pow_of_modEq umod hρq.pow_eq_one
  · exact ((hρ.pow_of_coprime _ ucop).eq_orderOf).symm

/-- The input `Θ_{0,1}(X^m) = X^m/(1-X^m)`. -/
def thetaRat (𝕜 : Type) [Field 𝕜] (m : ℕ) : RatFunc 𝕜 := rf (X ^ m) / rf (1 - X ^ m)

omit [IsAlgClosed 𝕜] in
theorem theta_reg {y : 𝕜} {m : ℕ} (h : y ^ m ≠ 1) : Reg y (thetaRat 𝕜 m) :=
  reg_frac y _ _ (by simpa [sub_eq_zero] using fun e => h e.symm)

omit [IsAlgClosed 𝕜] in
theorem theta_pole {y : 𝕜} {m : ℕ} (hm : 0 < m) (h : y ^ m = 1) : ¬ Reg y (thetaRat 𝕜 m) := by
  refine pole_frac y _ _ (by simp [h]) ?_ (by simp [h])
  intro e
  have := congrArg (Polynomial.eval 0) e
  simp [hm.ne'] at this

variable {l : ℕ} [hp : Fact l.Prime]

/-- The pole argument of Lemma `mixed:diffgen`. -/
theorem no_rational_solution (tors : ∀ c : 𝕜, c ≠ 0 → ∃ n : ℕ, 0 < n ∧ c ^ n = 1)
    {q : ℕ} (hq : 2 ≤ q) (unitq : (q : 𝕜) ≠ 0) {M : Type} [Fintype M] (m : M → ℕ)
    (minj : Function.Injective m) (mq : ∀ i, ¬ q ∣ m i) (mc : ∀ i, (m i : 𝕜) ≠ 0)
    (P : M → 𝕜[X]) (hP : ∀ i, P i ≠ 0 → 1 ≤ (P i).natDegree) (active : ∃ i, P i ≠ 0)
    (G : 𝕜[X]) (hG : 1 ≤ G.natDegree) (Z : RatFunc 𝕜)
    (eq : Z = ∑ i, (P i).eval₂ RatFunc.C (thetaRat 𝕜 (m i)) + G.eval₂ RatFunc.C (sig q Z)) :
    False := by
  classical
  have q0 : 0 < q := by omega
  have ordpos : ∀ y : 𝕜, y ≠ 0 → 0 < orderOf y := fun y hy =>
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr (tors y hy))
  -- one step backwards
  have step : ∀ y : 𝕜, y ≠ 0 → ¬ Reg y Z → ∃ z : 𝕜, z ≠ 0 ∧ ¬ Reg z Z ∧ orderOf y < orderOf z := by
    intro y hy hZ
    obtain ⟨z, hz, oz⟩ := root_of_order q0 unitq y (ordpos y hy)
    have z0 : z ≠ 0 := by
      rintro rfl
      exact hy (by rw [← hz, zero_pow q0.ne'])
    refine ⟨z, z0, ?_, ?_⟩
    · intro hr
      have hs : ¬ Reg z (sig q Z) := (sig_reg_iff q0 z Z).mpr (by rwa [hz])
      apply pole_eval hs G hG
      have e : G.eval₂ RatFunc.C (sig q Z) =
          Z - ∑ i, (P i).eval₂ RatFunc.C (thetaRat 𝕜 (m i)) := by
        rw [eq_sub_iff_add_eq, add_comm]
        exact eq.symm
      rw [e]
      refine reg_sub hr (reg_sum _ _ fun i _ => reg_eval (theta_reg fun h1 => mq i ?_) _)
      exact (Dvd.intro _ oz.symm).trans (orderOf_dvd_of_pow_eq_one h1)
    · rw [oz]
      have := ordpos y hy
      nlinarith
  have nopole : ∀ y : 𝕜, y ≠ 0 → Reg y Z := by
    intro y hy
    by_contra hZ
    let S := Z.denom.roots.toFinset.filter (fun y => y ≠ 0)
    have mem : ∀ y : 𝕜, y ∈ S ↔ y ≠ 0 ∧ ¬ Reg y Z := by
      intro y
      rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots Z.denom_ne_zero, IsRoot.def,
        pole_iff, and_comm]
    obtain ⟨y1, h1, top⟩ := Finset.exists_max_image S orderOf ⟨y, (mem y).mpr ⟨hy, hZ⟩⟩
    obtain ⟨z, z0, hz, lt⟩ := step y1 ((mem y1).mp h1).1 ((mem y1).mp h1).2
    exact (top z ((mem z).mpr ⟨z0, hz⟩)).not_gt lt
  -- the largest active site
  obtain ⟨i0, h0, top⟩ := Finset.exists_max_image (Finset.univ.filter fun i => P i ≠ 0) m
    (active.imp fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hi0 := (Finset.mem_filter.mp h0).2
  have mpos : 0 < m i0 := Nat.pos_of_ne_zero fun e => mc i0 (by rw [e, Nat.cast_zero])
  have : NeZero (m i0 : 𝕜) := ⟨mc i0⟩
  have : NeZero (m i0) := ⟨mpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕜 (m i0)
  have ζ0 : ζ ≠ 0 := hζ.ne_zero mpos.ne'
  apply pole_eval (theta_pole mpos hζ.pow_eq_one) (P i0) (hP i0 hi0)
  have e : (P i0).eval₂ RatFunc.C (thetaRat 𝕜 (m i0)) =
      Z - G.eval₂ RatFunc.C (sig q Z) -
        ∑ i ∈ Finset.univ.erase i0, (P i).eval₂ RatFunc.C (thetaRat 𝕜 (m i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at eq
    linear_combination -eq
  rw [e]
  refine reg_sub (reg_sub (nopole ζ ζ0) (reg_eval ?_ G)) (reg_sum _ _ fun i hi => ?_)
  · by_contra hs
    exact (sig_reg_iff q0 ζ Z).mp hs (nopole _ (pow_ne_zero q ζ0))
  · by_cases hPi : P i = 0
    · rw [hPi, eval₂_zero]
      simp [Reg]
    · refine reg_eval (theta_reg fun h1 => ?_) _
      have dv := hζ.dvd_of_pow_eq_one _ h1
      have le := top i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩)
      have pos : 0 < m i := Nat.pos_of_ne_zero fun e => mc i (by rw [e, Nat.cast_zero])
      have := Nat.le_antisymm le (Nat.le_of_dvd pos dv)
      exact (Finset.mem_erase.mp hi).1 (minj this)

end CandidateII.Mixed
