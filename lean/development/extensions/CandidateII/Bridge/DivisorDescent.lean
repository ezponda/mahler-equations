import Core.Return176
import Core.Log255

/-!
# Proposition 2.4 of Article II, divisor side

`cob q D` says that `D(y) = u(y^q) - u(y)` for a finitely supported rational function `u` on `C^×`, that
is, the class `[D]` vanishes. `II106.divA t i m y` is `ord_{y^m} Ā_i = (P_m d_i)(y)`.

* `cob_pow_iff`: for every `m ≥ 1` the class of `y ↦ D(y^m)` vanishes exactly when that of `D` does. No
  relation between `m` and `q` or `ℓ` is needed. The proof descends along the fibres of `y ↦ y^m`: by
  averaging when `(m,q) = 1`; when `m ∣ q`, `u` is constant on the fibres.
* `integral_of_cob`: if `D` takes integral values and `ℓ ∤ q`, then `u` is integral.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Bridge

open II106 II176

variable {C : Type} [Field C] [IsAlgClosed C] {q : ℕ}

attribute [local instance] II176.rootFin

/-- Descent when `m` is prime to `q`. -/
theorem cob_descend_coprime {m : ℕ} (hm : 0 < m) (hmq : Nat.Coprime m q) {D : Cˣ → ℚ}
    (h : cob q (fun y => D (y ^ m))) : cob q D := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u, hu⟩ := h
  let c : ℚ := Fintype.card (rootsOfUnity m C)
  have hc : c ≠ 0 := by
    have : 0 < Fintype.card (rootsOfUnity m C) := Fintype.card_pos
    exact Nat.cast_ne_zero.mpr this.ne'
  refine ⟨c⁻¹ • W m u, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := rootSurj hm z
  have hbij : Function.Bijective (fun ζ : rootsOfUnity m C => ζ ^ q) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro a b hab
    have ha : (a : rootsOfUnity m C) ^ m = 1 := Subtype.ext ((mem_rootsOfUnity m _).mp a.property)
    have hb : (b : rootsOfUnity m C) ^ m = 1 := Subtype.ext ((mem_rootsOfUnity m _).mp b.property)
    have h1 : (a * b⁻¹) ^ q = 1 := by
      have hab' : a ^ q = b ^ q := hab
      rw [mul_pow, inv_pow, hab', mul_inv_cancel]
    have h2 : (a * b⁻¹) ^ m = 1 := by rw [mul_pow, inv_pow, ha, hb, inv_one, mul_one]
    have h3 := pow_gcd_eq_one.mpr ⟨h2, h1⟩
    rw [hmq, pow_one] at h3
    exact mul_inv_eq_one.mp h3
  have e1 : W m u ((x ^ m) ^ q) = ∑ ζ : rootsOfUnity m C, u ((x * ζ.val) ^ q) := by
    rw [← pow_mul, mul_comm m q, pow_mul, fibre]
    refine (Fintype.sum_bijective _ hbij _ _ (fun ζ => ?_)).symm
    rw [mul_pow]
    rfl
  have e2 : W m u (x ^ m) = ∑ ζ : rootsOfUnity m C, u (x * ζ.val) := fibre u x
  have e3 : W m u ((x ^ m) ^ q) - W m u (x ^ m) = c * D (x ^ m) := by
    rw [e1, e2, ← Finset.sum_sub_distrib]
    have : ∀ ζ : rootsOfUnity m C, u ((x * ζ.val) ^ q) - u (x * ζ.val) = D (x ^ m) := by
      intro ζ
      rw [← hu]
      dsimp only
      rw [mul_pow, (mem_rootsOfUnity m _).mp ζ.property, mul_one]
    rw [Finset.sum_congr rfl (fun ζ _ => this ζ), Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub, e3,
    inv_mul_cancel_left₀ hc]

/-- Descent when `m` divides `q`. -/
theorem cob_descend_dvd {m : ℕ} (hm : 0 < m) (hmq : m ∣ q) {D : Cˣ → ℚ}
    (h : cob q (fun y => D (y ^ m))) : cob q D := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u, hu⟩ := h
  let c : ℚ := Fintype.card (rootsOfUnity m C)
  have hc : c ≠ 0 := by
    have : 0 < Fintype.card (rootsOfUnity m C) := Fintype.card_pos
    exact Nat.cast_ne_zero.mpr this.ne'
  have inv (x : Cˣ) (ζ : rootsOfUnity m C) : u (x * ζ.val) = u x := by
    have h1 := hu (x * ζ.val)
    have h2 := hu x
    have hz : (ζ.val : Cˣ) ^ m = 1 := (mem_rootsOfUnity m _).mp ζ.property
    have hz' : (ζ.val : Cˣ) ^ q = 1 := by
      obtain ⟨r, rfl⟩ := hmq
      rw [pow_mul, hz, one_pow]
    dsimp only at h1 h2
    rw [mul_pow, mul_pow, hz, hz', mul_one, mul_one] at h1
    linarith
  have val (x : Cˣ) : W m u (x ^ m) = c * u x := by
    rw [fibre, Finset.sum_congr rfl (fun ζ _ => inv x ζ), Finset.sum_const, nsmul_eq_mul]
    rfl
  refine ⟨c⁻¹ • W m u, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := rootSurj hm z
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← pow_mul, mul_comm m q,
    pow_mul, val, val, inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc]
  exact hu x

/-- The class of `y ↦ D(y^m)` vanishes exactly when the class of `D` does, for every `m ≥ 1`. -/
theorem cob_pow_iff {m : ℕ} (hm : 0 < m) (D : Cˣ → ℚ) :
    cob q (fun y => D (y ^ m)) ↔ cob q D := by
  constructor
  · induction m using Nat.strong_induction_on generalizing D with
    | h m ih =>
      intro h
      by_cases hg : Nat.gcd m q = 1
      · exact cob_descend_coprime hm hg h
      · have g0 : 0 < Nat.gcd m q := Nat.gcd_pos_of_pos_left _ hm
        obtain ⟨r, hr⟩ := Nat.gcd_dvd_left m q
        have r0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have hlt : r < m := by
          have h2 : 2 ≤ Nat.gcd m q := by omega
          calc r < 2 * r := by omega
            _ ≤ Nat.gcd m q * r := Nat.mul_le_mul_right r h2
            _ = m := hr.symm
        refine ih r hlt r0 D (cob_descend_dvd (m := Nat.gcd m q) g0 (Nat.gcd_dvd_right m q)
          (D := fun y => D (y ^ r)) ?_)
        convert h using 2
        rw [← pow_mul, ← hr]
  · rintro ⟨u, hu⟩
    refine ⟨pull m u, fun y => ?_⟩
    rw [pull_apply hm, pull_apply hm, ← pow_mul, mul_comm q m, pow_mul]
    exact hu (y ^ m)

/-- If `u(y^q) - u(y)` is integral for all `y` and `ℓ ∤ q`, then `u` is integral. -/
theorem integral_of_cob {l : ℕ} [Fact l.Prime] [CharP C l] (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (u : Cˣ →₀ ℚ) (h : ∀ y, ∃ n : ℤ, u (y ^ q) - u y = n) (y : Cˣ) : ∃ n : ℤ, u y = n := by
  by_contra hy
  let S : Set Cˣ := {x | ¬ ∃ n : ℤ, u x = n}
  have fin : S.Finite := u.support.finite_toSet.subset (fun x hx => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    exact hx ⟨0, by rw [h0, Int.cast_zero]⟩)
  have back (x : Cˣ) (hx : x ^ q ∈ S) : x ∈ S := by
    rintro ⟨n, hn⟩
    obtain ⟨k, hk⟩ := h x
    exact hx ⟨k + n, by push_cast; rw [← hk, ← hn]; ring⟩
  have q0 : 0 < q := by omega
  choose r hr using fun x : Cˣ => rootSurj q0 x
  have : Finite S := fin
  let g : S → S := fun x => ⟨r x.val, back _ (by rw [hr]; exact x.property)⟩
  have ginj : Function.Injective g := by
    intro a b hab
    have := congrArg (fun z : S => z.val ^ q) hab
    simp only [g, hr] at this
    exact Subtype.ext this
  have gsurj := Finite.surjective_of_injective ginj
  have : NeZero (q : C) := ⟨fun h0 => (Fact.out : l.Prime).coprime_iff_not_dvd.mp hql.symm
    ((CharP.cast_eq_zero_iff C l q).mp h0)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot C q
  have z0 : ζ ≠ 0 := hζ.ne_zero q0.ne'
  let z : Cˣ := Units.mk0 ζ z0
  have hz : z ^ q = 1 := Units.ext (by simpa [z] using hζ.pow_eq_one)
  have hz1 : z ≠ 1 := by
    intro h1
    exact hζ.ne_one (by omega) (by simpa [z] using congrArg Units.val h1)
  have hm : r y * z ∈ S := back _ (by rw [mul_pow, hz, mul_one, hr]; exact hy)
  obtain ⟨w, hw⟩ := gsurj ⟨r y * z, hm⟩
  have hw' : r w.val = r y * z := congrArg Subtype.val hw
  have e : w.val = y := by rw [← hr w.val, hw', mul_pow, hz, mul_one, hr]
  rw [e] at hw'
  exact hz1 (mul_eq_left.mp hw'.symm)

end CandidateII.Bridge
