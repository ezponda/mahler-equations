import CandidateI.BridgeOrbit
import ArticleOne.I4BaseOperatorJets

/-!
# Proposition 16.5 (`orbitcriterion`), independence: the factor `D`

Article I, proof of Proposition `orbitcriterion`, third paragraph. `τ(X_p) = p X_p`; here
`τ^s` is `I4Base.Operators.eulerPolynomial S s`, which multiplies the coefficient of `X^a` by
`s(a)^s` (`coeff_tau`). Let `Δ(0) ≠ 0` and `supp Δ ⊄ W`, `W` a subspace of `ℚ^S`.

* `exists_prime_factor`: some prime factor `D` of `Δ` has `supp D ⊄ W`, since `W` is closed under
  addition.
* `exists_last`: the images `τ^j D` are pairwise not associated, so finitely many of them divide
  `Δ`. Replace `D` by the last one.
* `top_zero`: with this `D`, the coefficient `P` of highest order of a relation is `0`. The
  printed proof compares the multiplicity of `τ^n D`. Here it is enough that `τ^n D` is a prime
  factor of `τ^n Δ` and divides neither `P` nor `τ^k Δ` for `k < n`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Base I4Base.Operators I4Contacto Finset MvPolynomial
open scoped Classical

namespace CandidateI.Orbits.Divisors
noncomputable section

variable {S : Alphabet}

theorem coeff_tau (s : ℕ) (P : MvPolynomial S K) (a : Expn S) :
    (eulerPolynomial S s P).coeff a = (index S a : K) ^ s * P.coeff a := by
  rw [← MvPolynomial.coeff_coe, ← eulerPolynomial_coe, coeffEulerRow, MvPolynomial.coeff_coe]

theorem tau_add (s t : ℕ) (P : MvPolynomial S K) :
    eulerPolynomial S s (eulerPolynomial S t P) = eulerPolynomial S (s + t) P := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_tau, coeff_tau, coeff_tau, pow_add, mul_assoc]

theorem tau_zero (P : MvPolynomial S K) : eulerPolynomial S 0 P = P := by
  apply MvPolynomial.ext
  intro a
  rw [coeff_tau, pow_zero, one_mul]

/-- `τ^s` is an automorphism of `K[X_p : p ∈ S]`. -/
def tau (hs : PrimeSet S) (s : ℕ) : MvPolynomial S K ≃ₐ[K] MvPolynomial S K :=
  AlgEquiv.ofAlgHom (eulerPolynomial S s) (aeval fun p => C (eulerWeight S s p)⁻¹ * X p)
    (by
      apply algHom_ext
      intro p
      have nz : eulerWeight S s p ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p p.property).ne_zero)
      rw [AlgHom.comp_apply, aeval_X, map_mul, aeval_X, aeval_C, algebraMap_eq, ← mul_assoc,
        ← C_mul, inv_mul_cancel₀ nz, C_1, one_mul, AlgHom.id_apply])
    (by
      apply algHom_ext
      intro p
      have nz : eulerWeight S s p ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (hs p p.property).ne_zero)
      rw [AlgHom.comp_apply, aeval_X, map_mul, aeval_X, aeval_C, algebraMap_eq, ← mul_assoc,
        ← C_mul, mul_inv_cancel₀ nz, C_1, one_mul, AlgHom.id_apply])

theorem tau_apply (hs : PrimeSet S) (s : ℕ) (P : MvPolynomial S K) :
    tau hs s P = eulerPolynomial S s P := rfl

theorem index_ne (hs : PrimeSet S) (a : Expn S) : (index S a : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (indexPos hs a).ne'

theorem mem_support_tau (hs : PrimeSet S) (s : ℕ) (P : MvPolynomial S K) (a : Expn S) :
    a ∈ (eulerPolynomial S s P).support ↔ a ∈ P.support := by
  rw [mem_support_iff, mem_support_iff, coeff_tau, Ne, mul_eq_zero, not_or]
  exact and_iff_right (pow_ne_zero _ (index_ne hs a))

theorem constantCoeff_tau (s : ℕ) (P : MvPolynomial S K) :
    constantCoeff (eulerPolynomial S s P) = constantCoeff P := by
  rw [constantCoeff_eq, constantCoeff_eq, coeff_tau]
  simp [index]

theorem prime_tau (hs : PrimeSet S) (s : ℕ) {D : MvPolynomial S K} (h : Prime D) :
    Prime (eulerPolynomial S s D) := by
  rw [← tau_apply hs]
  exact (MulEquiv.prime_iff (tau hs s)).mpr h

theorem one_lt_index (hs : PrimeSet S) {a : Expn S} (h : a ≠ 0) : 1 < index S a := by
  refine lt_of_le_of_ne (indexPos hs a) fun e => h (indexInj hs ?_)
  rw [← e]
  simp [index]

/-- Some prime factor of `Δ` has a support outside `W`. -/
theorem exists_prime_factor (W : Submodule ℚ (S → ℚ)) {Δ : MvPolynomial S K}
    (hW : ¬ ∀ a ∈ Δ.support, Width.vec a ∈ W) :
    ∃ D, Prime D ∧ D ∣ Δ ∧ ¬ ∀ a ∈ D.support, Width.vec a ∈ W := by
  by_contra hne
  have inside : ∀ D : MvPolynomial S K, Prime D → D ∣ Δ → ∀ a ∈ D.support, Width.vec a ∈ W := by
    intro D hD hd
    by_contra h
    exact hne ⟨D, hD, hd, h⟩
  apply hW
  have key : ∀ Q : MvPolynomial S K, Q ∣ Δ → ∀ a ∈ Q.support, Width.vec a ∈ W := by
    intro Q
    refine UniqueFactorizationMonoid.induction_on_prime
      (P := fun Q => Q ∣ Δ → ∀ a ∈ Q.support, Width.vec a ∈ W) Q ?_ ?_ ?_
    · intro _ a ha
      simp at ha
    · intro u hu _ a ha
      obtain ⟨c, _, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
      have : a = 0 := by
        by_contra h
        rw [mem_support_iff, coeff_C, ite_eq_right (Ne.symm h)] at ha
        exact ha rfl
      rw [this, Width.vec_zero]
      exact W.zero_mem
    · intro b p _ hp ih hd a ha
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p b ha)
      have h := W.add_mem (inside p hp ((dvd_mul_right p b).trans hd) x hx)
        (ih ((dvd_mul_left b p).trans hd) y hy)
      have e : Width.vec (x + y) = Width.vec x + Width.vec y := by
        funext i
        simp [Width.vec]
      rw [e]
      exact h
  exact key Δ dvd_rfl

/-- The images `τ^j D` are pairwise not associated when `D(0) ≠ 0` and `D` has a nonconstant
monomial. -/
theorem tau_separated (hs : PrimeSet S) {D : MvPolynomial S K} (h0 : constantCoeff D ≠ 0)
    {b : Expn S} (hb : b ∈ D.support) (b0 : b ≠ 0) {i j : ℕ}
    (h : Associated (eulerPolynomial S i D) (eulerPolynomial S j D)) : i = j := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨c, _, e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [e] at hu
  have hc : c = 1 := by
    have t := congrArg constantCoeff hu
    rw [map_mul, constantCoeff_tau, constantCoeff_tau, constantCoeff_C] at t
    exact mul_left_cancel₀ h0 (t.trans (mul_one _).symm)
  have t := congrArg (fun P : MvPolynomial S K => P.coeff b) hu
  beta_reduce at t
  rw [hc, C_1, mul_one, coeff_tau, coeff_tau] at t
  have p := mul_right_cancel₀ (mem_support_iff.mp hb) t
  have q : index S b ^ i = index S b ^ j := by exact_mod_cast p
  exact (Nat.pow_right_injective (one_lt_index hs b0)) q

/-- A prime factor `D` of `Δ` with `supp D ⊄ W` and `τ^j D ∤ Δ` for every `j > 0`. -/
theorem exists_last (hs : PrimeSet S) (W : Submodule ℚ (S → ℚ)) {Δ : MvPolynomial S K}
    (h0 : constantCoeff Δ ≠ 0) (hW : ¬ ∀ a ∈ Δ.support, Width.vec a ∈ W) :
    ∃ D, Prime D ∧ D ∣ Δ ∧ (¬ ∀ a ∈ D.support, Width.vec a ∈ W) ∧
      ∀ j, 0 < j → ¬ eulerPolynomial S j D ∣ Δ := by
  obtain ⟨D, pD, dD, sD⟩ := exists_prime_factor W hW
  have D0 : constantCoeff D ≠ 0 := by
    intro z
    obtain ⟨Q, rfl⟩ := dD
    exact h0 (by rw [map_mul, z, zero_mul])
  have ex : ∃ b ∈ D.support, Width.vec b ∉ W := by
    by_contra h
    exact sD fun a ha => by
      by_contra n
      exact h ⟨a, ha, n⟩
  obtain ⟨b, hb, nb⟩ := ex
  have b0 : b ≠ 0 := by
    rintro rfl
    exact nb (by rw [Width.vec_zero]; exact W.zero_mem)
  have hΔ : Δ ≠ 0 := by
    rintro rfl
    exact h0 (map_zero _)
  let J : Set ℕ := {j | eulerPolynomial S j D ∣ Δ}
  have fin : J.Finite := by
    have q (j : ℕ) : ∃ q, j ∈ J → q ∈ UniqueFactorizationMonoid.factors Δ ∧
        Associated (eulerPolynomial S j D) q := by
      by_cases h : j ∈ J
      · obtain ⟨q, hq, as⟩ :=
          UniqueFactorizationMonoid.exists_mem_factors_of_dvd hΔ (prime_tau hs j pD).irreducible h
        exact ⟨q, fun _ => ⟨hq, as⟩⟩
      · exact ⟨0, fun h' => (h h').elim⟩
    choose q hq using q
    refine Set.Finite.of_finite_image (f := q)
      ((UniqueFactorizationMonoid.factors Δ).toFinset.finite_toSet.subset ?_) ?_
    · rintro _ ⟨j, hj, rfl⟩
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (hq j hj).1)
    · intro i hi j hj e
      exact tau_separated hs D0 hb b0 ((hq i hi).2.trans (e ▸ (hq j hj).2.symm))
  obtain ⟨m, hm, max⟩ := Set.exists_max_image J id fin
    ⟨0, show eulerPolynomial S 0 D ∣ Δ by rw [tau_zero]; exact dD⟩
  refine ⟨eulerPolynomial S m D, prime_tau hs m pD, hm, fun h => nb ?_, fun j hj hd => ?_⟩
  · exact h b ((mem_support_tau hs m D b).mpr hb)
  · rw [tau_add] at hd
    have := max (j + m) hd
    simp only [id] at this
    omega

/-- **The coefficient of highest order vanishes.** `Δ` is the least common multiple of the
denominators `den j` of the reduced fractions `num j / den j`, `supp Δ ⊄ W` and `supp P ⊆ W`. If
`P · τ^n(num j / den j)` has denominator dividing `∏_{k < n} τ^k Δ` for every `j`, then `P = 0`. -/
theorem top_zero (hs : PrimeSet S) {J : Type} (den num : J → MvPolynomial S K)
    (red : ∀ j, IsRelPrime (den j) (num j)) {Δ : MvPolynomial S K}
    (lcm : ∀ C : MvPolynomial S K, (∀ j, den j ∣ C) ↔ Δ ∣ C) (h0 : constantCoeff Δ ≠ 0)
    (W : Submodule ℚ (S → ℚ)) (hW : ¬ ∀ a ∈ Δ.support, Width.vec a ∈ W) (n : ℕ)
    {P : MvPolynomial S K} (hP : ∀ a ∈ P.support, Width.vec a ∈ W)
    (h : ∀ j, eulerPolynomial S n (den j) ∣
      (∏ k ∈ range n, eulerPolynomial S k Δ) * P * eulerPolynomial S n (num j)) : P = 0 := by
  by_contra P0
  obtain ⟨D, pD, dD, sD, last⟩ := exists_last hs W h0 hW
  let t := tau hs n
  let Q := ∏ k ∈ range n, eulerPolynomial S k Δ
  have step (j : J) : den j ∣ t.symm (Q * P) := by
    have e := map_dvd t.symm (h j)
    rw [map_mul, ← tau_apply hs, ← tau_apply hs, AlgEquiv.symm_apply_apply,
      AlgEquiv.symm_apply_apply] at e
    exact (red j).dvd_of_dvd_mul_right e
  have dΔ : t Δ ∣ Q * P := by
    have e := map_dvd t ((lcm _).mp step)
    rwa [AlgEquiv.apply_symm_apply] at e
  have pt : Prime (eulerPolynomial S n D) := prime_tau hs n pD
  have dt : eulerPolynomial S n D ∣ Q * P := (map_dvd t dD).trans dΔ
  have D0 : constantCoeff D ≠ 0 := by
    intro z
    obtain ⟨R, rfl⟩ := dD
    exact h0 (by rw [map_mul, z, zero_mul])
  rcases pt.dvd_or_dvd dt with hQ | hP'
  · obtain ⟨k, hk, hd⟩ := (Prime.dvd_finsetProd_iff pt _).mp hQ
    have hkn := Finset.mem_range.mp hk
    apply last (n - k) (by omega)
    have e : eulerPolynomial S n D = tau hs k (eulerPolynomial S (n - k) D) := by
      rw [tau_apply, tau_add]
      congr 2
      omega
    have f := map_dvd (tau hs k).symm hd
    rwa [e, AlgEquiv.symm_apply_apply, ← tau_apply hs k Δ, AlgEquiv.symm_apply_apply] at f
  · apply sD
    intro a ha
    exact Forms.support_le_of_dvd P0 hP' (by rw [constantCoeff_tau]; exact D0) hP a
      ((mem_support_tau hs n D a).mpr ha)

end
end CandidateI.Orbits.Divisors
