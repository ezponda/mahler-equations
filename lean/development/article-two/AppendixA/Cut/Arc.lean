import Mathlib

/-!
# Run 192 · the arc in a valued algebraically closed field

`ArcVal C Ω`: a valuation subring `V` of `Ω` and an injective `ι : C[[z]] → Ω` with image in
`V`, units to units and `v(ι z) = γ < 1` (precision P1 of round 188; built in `Cut.lean` by
Chevalley's extension theorem). Here:

* `val_eq`: `v(ι f) = γ^{ord f}`; `val_le_of_order`, `order_of_val`;
* `diff`: `v(f(y) − f(t)) ≤ max_i v(yᵢ − tᵢ)` for integral `y, t`;
* `monic_root`: roots of monic integral polynomials are integral (precision P4);
* `sep`: for integral `δ`, a nonzero `ℓ ∈ C[b]` with `v(δᵢ) ≤ v(Σ (uᵢ + bᵢ) δᵢ)` where
  `ℓ(b) ≠ 0` (precision P3: the linear form is chosen after the points).
-/

noncomputable section

namespace A192

open MvPolynomial

structure ArcVal (C : Type*) [Field C] (Ω : Type*) [Field Ω] [Algebra C Ω] where
  V : ValuationSubring Ω
  ι : PowerSeries C →ₐ[C] Ω
  inj : Function.Injective ι
  le_one : ∀ f, V.valuation (ι f) ≤ 1
  unit : ∀ f, IsUnit f → V.valuation (ι f) = 1
  lt_one : V.valuation (ι PowerSeries.X) < 1

namespace ArcVal

variable {C : Type*} [Field C] {Ω : Type*} [Field Ω] [Algebra C Ω] (A : ArcVal C Ω)

local notation "v" => A.V.valuation

lemma gamma_ne_zero : v (A.ι PowerSeries.X) ≠ 0 := by
  rw [Ne, Valuation.zero_iff]
  intro h
  exact PowerSeries.X_ne_zero (A.inj (h.trans (map_zero A.ι).symm))

lemma val_eq {f : PowerSeries C} (hf : f ≠ 0) :
    v (A.ι f) = v (A.ι PowerSeries.X) ^ f.order.toNat := by
  obtain ⟨u, hu⟩ := PowerSeries.X_pow_order_dvd (φ := f)
  have h := PowerSeries.coeff_order hf
  set k := f.order.toNat with hk
  have hu0 : PowerSeries.constantCoeff u ≠ 0 := by
    rw [hu, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at h
    simpa using h
  have hunit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hu0)
  conv_lhs => rw [hu]
  rw [map_mul, map_mul, map_pow, map_pow, A.unit u hunit, mul_one]

lemma val_C (c : C) : v (algebraMap C Ω c) ≤ 1 := by
  rw [← A.ι.commutes c]; exact A.le_one _

lemma val_le_of_order {f : PowerSeries C} {w : ℕ} (h : (w : ℕ∞) ≤ f.order) :
    v (A.ι f) ≤ v (A.ι PowerSeries.X) ^ w := by
  by_cases hf : f = 0
  · rw [hf, map_zero, map_zero]; exact zero_le
  rw [A.val_eq hf]
  have hw : w ≤ f.order.toNat := by
    have h' : f.order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
    rw [← ENat.natCast_toNat h'] at h
    exact_mod_cast h
  exact pow_le_pow_right_of_le_one' (A.le_one _) hw

lemma order_of_val {f : PowerSeries C} {N w : ℕ}
    (h : v (A.ι f) ^ N ≤ v (A.ι PowerSeries.X) ^ w) : (w : ℕ∞) ≤ (N : ℕ∞) * f.order := by
  have hγ := A.lt_one
  have hγ0 : 0 < v (A.ι PowerSeries.X) := zero_lt_iff.mpr A.gamma_ne_zero
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw; simp
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [pow_zero] at h
    exact absurd h (not_le.mpr (pow_lt_one₀ zero_le hγ hw.ne'))
  by_cases hf : f = 0
  · rw [hf, PowerSeries.order_zero, ENat.mul_top (by exact_mod_cast hN.ne')]; exact le_top
  rw [A.val_eq hf, ← pow_mul] at h
  have h' : f.order ≠ ⊤ := by rwa [Ne, PowerSeries.order_eq_top]
  rw [← ENat.natCast_toNat h']
  by_contra hlt
  push Not at hlt
  have hlt' : f.order.toNat * N < w := by
    have : ((N * f.order.toNat : ℕ) : ℕ∞) < w := by exact_mod_cast hlt
    have := (Nat.cast_lt (α := ℕ∞)).mp this
    linarith
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt hlt'
  rw [hr, pow_add, pow_add, pow_one] at h
  have hpos : 0 < v (A.ι PowerSeries.X) ^ (f.order.toNat * N) := pow_pos hγ0 _
  have h1 : v (A.ι PowerSeries.X) ^ (f.order.toNat * N) * v (A.ι PowerSeries.X) ^ r *
      v (A.ι PowerSeries.X) < v (A.ι PowerSeries.X) ^ (f.order.toNat * N) := by
    rw [mul_assoc]
    refine mul_lt_of_lt_one_right hpos ?_
    calc v (A.ι PowerSeries.X) ^ r * v (A.ι PowerSeries.X) ≤ 1 * v (A.ι PowerSeries.X) := by
          gcongr; exact pow_le_one₀ zero_le hγ.le
      _ < 1 := by rw [one_mul]; exact hγ
  exact absurd h (not_le.mpr h1)

/-- **The difference bound.** -/
lemma diff {σ : Type*} (y t : σ → Ω) (hy : ∀ i, v (y i) ≤ 1) (ht : ∀ i, v (t i) ≤ 1)
    (M : _) (hM : ∀ i, v (y i - t i) ≤ M) (f : MvPolynomial σ C) :
    v (aeval y f - aeval t f) ≤ M ∧ v (aeval y f) ≤ 1 ∧ v (aeval t f) ≤ 1 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, sub_self, map_zero]; exact ⟨zero_le, A.val_C c, A.val_C c⟩
  | add p q hp hq =>
    simp only [map_add]
    refine ⟨?_, (Valuation.map_add _ _ _).trans (max_le hp.2.1 hq.2.1),
      (Valuation.map_add _ _ _).trans (max_le hp.2.2 hq.2.2)⟩
    rw [add_sub_add_comm]
    exact (Valuation.map_add _ _ _).trans (max_le hp.1 hq.1)
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    refine ⟨?_, ?_, ?_⟩
    · rw [show aeval y p * y i - aeval t p * t i =
        (aeval y p - aeval t p) * y i + aeval t p * (y i - t i) by ring]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        calc v (aeval y p - aeval t p) * v (y i) ≤ M * 1 := by gcongr; exact hp.1; exact hy i
          _ = M := mul_one M
      · rw [map_mul]
        calc v (aeval t p) * v (y i - t i) ≤ 1 * M := by gcongr; exact hp.2.2; exact hM i
          _ = M := one_mul M
    · calc v (aeval y p) * v (y i) ≤ 1 * 1 := by gcongr; exact hp.2.1; exact hy i
        _ = 1 := one_mul 1
    · calc v (aeval t p) * v (t i) ≤ 1 * 1 := by gcongr; exact hp.2.2; exact ht i
        _ = 1 := one_mul 1

end ArcVal

section Root

variable {Ω : Type*} [Field Ω] (V : ValuationSubring Ω)

/-- **Integrality of roots** (precision P4). -/
lemma monic_root {p : Polynomial Ω} (hp : p.Monic) (hc : ∀ k, V.valuation (p.coeff k) ≤ 1)
    {x : Ω} (hx : p.eval x = 0) : V.valuation x ≤ 1 := by
  by_contra h
  push Not at h
  set n := p.natDegree
  have hx0 : V.valuation x ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hsum : p.eval x = x ^ n + ∑ k ∈ Finset.range n, p.coeff k * x ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul,
      add_comm]
  have hlt : V.valuation (∑ k ∈ Finset.range n, p.coeff k * x ^ k) < V.valuation (x ^ n) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn]; simp
    refine Valuation.map_sum_lt _ ?_ fun k hk => ?_
    · rw [map_pow]; exact pow_ne_zero _ hx0
    · rw [map_mul, map_pow, map_pow]
      have hk' := Finset.mem_range.mp hk
      calc V.valuation (p.coeff k) * V.valuation x ^ k ≤ 1 * V.valuation x ^ k := by
            gcongr; exact hc k
        _ = V.valuation x ^ k := one_mul _
        _ < V.valuation x ^ n := pow_lt_pow_right₀ h hk'
  have := Valuation.map_add_eq_of_lt_left _ hlt
  rw [← hsum, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

end Root

section Sep

variable {C : Type*} [Field C] {Ω : Type*} [Field Ω] [Algebra C Ω] (V : ValuationSubring Ω)
  (hC : ∀ c : C, V.valuation (algebraMap C Ω c) ≤ 1)

/-- `C → V`. -/
def toV (c : C) : V := ⟨algebraMap C Ω c, (V.valuation_le_one_iff _).mp (hC c)⟩

/-- `C → V → k_V`. -/
def toRes : C →+* IsLocalRing.ResidueField V :=
  (IsLocalRing.residue V).comp
    { toFun := toV V hC
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b) }

include hC in
/-- **The separating linear form** (precision P3 of round 188). -/
theorem sep [Infinite C] {σ : Type*} [Fintype σ] (δ : σ → Ω) (hδ : ∀ i, V.valuation (δ i) ≤ 1)
    (uc : σ → C) :
    ∃ ℓ : MvPolynomial σ C, ℓ ≠ 0 ∧ ∀ b : σ → C, eval b ℓ ≠ 0 →
      ∀ i, V.valuation (δ i) ≤ V.valuation (∑ j, algebraMap C Ω (uc j + b j) * δ j) := by
  classical
  by_cases h0 : ∀ i, δ i = 0
  · refine ⟨1, one_ne_zero, fun b _ i => ?_⟩
    rw [h0 i, map_zero]; exact zero_le
  push Not at h0
  obtain ⟨i1, hi1⟩ := h0
  obtain ⟨i0, -, hi0⟩ := Finset.univ.exists_max_image (fun i => V.valuation (δ i))
    ⟨i1, Finset.mem_univ _⟩
  have hδ0 : δ i0 ≠ 0 := by
    intro h
    have := hi0 i1 (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hi1 this
  set d : σ → Ω := fun i => δ i / δ i0 with hd
  have hdv : ∀ i, V.valuation (d i) ≤ 1 := by
    intro i
    rw [hd, map_div₀]
    exact div_le_one_of_le₀ (hi0 i (Finset.mem_univ _)) zero_le
  set dV : σ → V := fun i => ⟨d i, (V.valuation_le_one_iff _).mp (hdv i)⟩ with hdV
  set j := toRes V hC
  letI : Algebra C (IsLocalRing.ResidueField V) := j.toAlgebra
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap C
    (IsLocalRing.ResidueField V)) (LinearMap.ker_eq_bot.mpr (RingHom.injective j))
  have hφj : ∀ c, φ (j c) = c := fun c => LinearMap.congr_fun hφ c
  set a : σ → C := fun i => φ (IsLocalRing.residue V (dV i)) with ha
  set ℓ : MvPolynomial σ C := ∑ i, MvPolynomial.C (a i) * (MvPolynomial.C (uc i) + X i) with hℓ
  have hevalℓ : ∀ b, eval b ℓ = ∑ i, a i * (uc i + b i) := by
    intro b; simp [hℓ]
  -- the element `s = Σ (uᵢ + bᵢ) dᵢ ∈ V` and its residue
  have hres : ∀ b, φ (IsLocalRing.residue V (∑ i, toV V hC (uc i + b i) * dV i)) =
      eval b ℓ := by
    intro b
    rw [hevalℓ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    have : IsLocalRing.residue V (toV V hC (uc i + b i)) = j (uc i + b i) := rfl
    rw [this, show j (uc i + b i) * IsLocalRing.residue V (dV i) =
      (uc i + b i) • IsLocalRing.residue V (dV i) from (Algebra.smul_def _ _).symm, map_smul,
      smul_eq_mul, mul_comm]
  have ha0 : a i0 = 1 := by
    have : dV i0 = 1 := Subtype.ext (by simp [hdV, hd, div_self hδ0])
    rw [ha]; simp only; rw [this, map_one, ← map_one j, hφj]
  refine ⟨ℓ, ?_, fun b hb i => ?_⟩
  · intro hℓ0
    have := hevalℓ (Function.update (fun i => -uc i) i0 (1 - uc i0))
    rw [hℓ0, map_zero] at this
    rw [Finset.sum_eq_single i0 (fun i _ hi => by
      rw [Function.update_of_ne hi]; ring) (fun h => absurd (Finset.mem_univ i0) h)] at this
    rw [Function.update_self, ha0] at this
    simp at this
  · set s : V := ∑ i, toV V hC (uc i + b i) * dV i with hs
    have hs1 : IsUnit s := by
      by_contra hsu
      have : IsLocalRing.residue V s = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hsu
      rw [← hres b, ← hs, this, map_zero] at hb
      exact hb rfl
    have hsv : V.valuation (s : Ω) = 1 := (V.valuation_eq_one_iff s).mp hs1
    have hsum : ∑ j', algebraMap C Ω (uc j' + b j') * δ j' = δ i0 * (s : Ω) := by
      rw [hs, show ((∑ i, toV V hC (uc i + b i) * dV i : V) : Ω) =
        ∑ i, ((toV V hC (uc i + b i) * dV i : V) : Ω) from map_sum V.subtype _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      show _ = δ i0 * (algebraMap C Ω (uc i + b i) * (δ i / δ i0))
      field_simp
    rw [hsum, map_mul, hsv, mul_one]
    exact hi0 i (Finset.mem_univ _)

end Sep

end A192
