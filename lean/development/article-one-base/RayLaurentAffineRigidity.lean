import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Matrix.Mul

/-! The one-variable case of Nishioka's affine rigidity lemma.
The argument applies to Laurent series, including a possible
principal part at zero. -/
namespace ArticleI.Manuscript

open HahnSeries

set_option autoImplicit false

private def rayLaurentExponent (q : ℕ) : ℤ →+ ℤ where
  toFun n := (q : ℤ)*n
  map_zero' := by simp
  map_add' m n := by simp [mul_add]

noncomputable def rayLaurentDilation (F : Type) [Field F] (q : ℕ) (hq : 2 ≤ q) :
    F⟦ℤ⟧ →+* F⟦ℤ⟧ :=
  embDomainRingHom (rayLaurentExponent q)
    (fun _ _ h => (mul_left_cancel₀ (by exact_mod_cast (show q ≠ 0 by omega)) h))
    (fun a b => by
      change (q : ℤ)*a ≤ (q : ℤ)*b ↔ a ≤ b
      have positive : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
      constructor
      · intro le
        by_contra! h
        exact (not_le_of_gt (Int.mul_lt_mul_of_pos_left h positive)) le
      · exact fun h => Int.mul_le_mul_of_nonneg_left h positive.le)

private theorem rayLaurentDilation_coeff_mul {F : Type} [Field F] (q : ℕ) (hq : 2 ≤ q)
    (f : F⟦ℤ⟧) (n : ℤ) :
    (rayLaurentDilation F q hq f).coeff ((q : ℤ)*n) = f.coeff n := by
  unfold rayLaurentDilation
  exact embDomain_coeff (a := n)

private theorem rayLaurentDilation_coeff_nondiv {F : Type} [Field F] (q : ℕ) (hq : 2 ≤ q)
    (f : F⟦ℤ⟧) (n : ℤ) (h : ¬ (q : ℤ) ∣ n) :
    (rayLaurentDilation F q hq f).coeff n = 0 := by
  unfold rayLaurentDilation
  apply embDomain_of_notMem_range
  rintro ⟨j, rfl⟩
  exact h ⟨j, rfl⟩

theorem rayLaurentAffineRigidity {F : Type} [Field F] (q : ℕ) (hq : 2 ≤ q)
    (f : F⟦ℤ⟧) (c d : F) (equation : rayLaurentDilation F q hq f = c • f + C d) :
    f = C (f.coeff 0) := by
  classical
  have coeff_at (n : ℤ) :
      (rayLaurentDilation F q hq f).coeff n = c * f.coeff n + (C d : F⟦ℤ⟧).coeff n := by
    rw [equation, coeff_add, coeff_smul, smul_eq_mul]
  have zero (n : ℤ) (hn : n ≠ 0) : f.coeff n = 0 := by
    by_cases hc : c = 0
    · have h := coeff_at ((q : ℤ)*n)
      rw [rayLaurentDilation_coeff_mul, hc, zero_mul, zero_add] at h
      rw [h]
      exact coeff_single_of_ne (mul_ne_zero (by exact_mod_cast (show q ≠ 0 by omega)) hn)
    · have descent (m : ℕ) : ∀ n : ℤ, n.natAbs = m → n ≠ 0 → f.coeff n = 0 := by
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro n abs hn
          have term : (C d : F⟦ℤ⟧).coeff n = 0 := coeff_single_of_ne hn
          by_cases divisible : (q : ℤ) ∣ n
          · obtain ⟨u, rfl⟩ := divisible
            have un : u ≠ 0 := by intro zu; exact hn (by rw [zu, mul_zero])
            have smaller : u.natAbs < m := by
              have dim : 0 < u.natAbs := Int.natAbs_pos.mpr un
              rw [← abs, Int.natAbs_mul, Int.natAbs_natCast]
              simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) dim
            have h := coeff_at ((q : ℤ)*u)
            rw [rayLaurentDilation_coeff_mul, ih u.natAbs smaller u rfl un, term, add_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left hc
          · have h := coeff_at n
            rw [rayLaurentDilation_coeff_nondiv q hq f n divisible, term, add_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left hc
      exact descent n.natAbs n rfl hn
  ext n
  by_cases hn : n = 0
  · subst n
    exact (coeff_single_same _ _).symm
  · rw [zero n hn]
    exact (coeff_single_of_ne hn).symm

theorem rayLaurentVectorRigidity {F S : Type} [Field F] [Fintype S] (q : ℕ) (hq : 2 ≤ q)
    (B : Matrix S S F) (injective : Function.Injective B.mulVec) (f : S → F⟦ℤ⟧)
    (equation : ∀ i, rayLaurentDilation F q hq (f i) = ∑ j, B i j • f j) :
    ∀ i, f i = C ((f i).coeff 0) := by
  classical
  have coeff_at (n : ℤ) :
      (fun i => (rayLaurentDilation F q hq (f i)).coeff n) =
        B.mulVec (fun i => (f i).coeff n) := by
    funext i
    rw [equation]
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_congr rfl fun j _ => coeff_smul
  have zero (n : ℤ) (hn : n ≠ 0) : (fun i => (f i).coeff n) = 0 := by
    have descent (m : ℕ) : ∀ n : ℤ, n.natAbs = m → n ≠ 0 → (fun i => (f i).coeff n) = 0 := by
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro n ab hn
        apply injective
        rw [Matrix.mulVec_zero, ← coeff_at]
        by_cases div : (q : ℤ) ∣ n
        · obtain ⟨u, rfl⟩ := div
          have un : u ≠ 0 := by intro h; exact hn (by rw [h, mul_zero])
          have lt : u.natAbs < m := by
            rw [← ab, Int.natAbs_mul, Int.natAbs_natCast]
            simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) (Int.natAbs_pos.mpr un)
          simpa only [rayLaurentDilation_coeff_mul] using ih u.natAbs lt u rfl un
        · funext i
          exact rayLaurentDilation_coeff_nondiv q hq (f i) n div
    exact descent n.natAbs n rfl hn
  intro i
  ext n
  by_cases hn : n = 0
  · subst n
    exact (coeff_single_same _ _).symm
  · exact (congrFun (zero n hn) i).trans (coeff_single_of_ne hn).symm

theorem rayLaurentGradientRigidity {F S : Type} [Field F] [Fintype S] (q : ℕ) (hq : 2 ≤ q)
    (B : Matrix S S F) (c : F) (nonzero : c ≠ 0) (f : S → F⟦ℤ⟧)
    (equation : ∀ i, ∑ j, B j i • rayLaurentDilation F q hq (f j) = c • f i) :
    ∀ i, f i = C ((f i).coeff 0) := by
  classical
  have coeff_at (n : ℤ) (i : S) :
      ∑ j, B j i * (rayLaurentDilation F q hq (f j)).coeff n = c * (f i).coeff n := by
    have read := congrArg (HahnSeries.coeff.addMonoidHom n) (equation i)
    rw [map_sum] at read
    simpa only [HahnSeries.coeff.addMonoidHom_apply, coeff_smul, smul_eq_mul] using read
  have higher (m : ℕ) : ∀ n : ℤ, n.natAbs = m → n ≠ 0 → ∀ i, (f i).coeff n = 0 := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n ab hn i
      have vanish : ∀ j, (rayLaurentDilation F q hq (f j)).coeff n = 0 := by
        intro j
        by_cases div : (q : ℤ) ∣ n
        · obtain ⟨u, rfl⟩ := div
          have un : u ≠ 0 := by intro h; exact hn (by rw [h, mul_zero])
          have lt : u.natAbs < m := by
            rw [← ab, Int.natAbs_mul, Int.natAbs_natCast]
            simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (show 1 < q by omega) (Int.natAbs_pos.mpr un)
          rw [rayLaurentDilation_coeff_mul]
          exact ih u.natAbs lt u rfl un j
        · exact rayLaurentDilation_coeff_nondiv q hq (f j) n div
      have read := coeff_at n i
      simp only [vanish, mul_zero, Finset.sum_const_zero] at read
      exact (mul_eq_zero.mp read.symm).resolve_left nonzero
  intro i
  ext n
  by_cases hn : n = 0
  · subst n
    exact (coeff_single_same _ _).symm
  · rw [higher n.natAbs n rfl hn i]
    exact (coeff_single_of_ne hn).symm

end ArticleI.Manuscript
