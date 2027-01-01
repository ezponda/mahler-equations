import StableI.FaceLocalBound

/-!
# From denominator monomials to the support in Article I, Corollary 8.3

For a nonzero coefficient of U in Q * U = N, trace a contribution back
to a monomial of N by decreasing total degree. Its numerical index is
the bounded factor. The remaining factor belongs to the multiplicative
closure of the denominator indices, so a common exponent can be chosen
for each individual coefficient.
-/

set_option autoImplicit false

open ArticleI I4Contacto Finset
open scoped Classical

namespace BetaI.Denominator

/-- Membership after clearing the two rational exponents. -/
def Ray (p q t : ℕ) : Prop :=
  ∃ m r s : ℕ, m ≠ 0 ∧ t^m = p^r * q^s

variable {p q x y : ℕ}

theorem Ray.one (p q : ℕ) : Ray p q 1 :=
  ⟨1, 0, 0, one_ne_zero, by simp⟩

theorem Ray.mul (hx : Ray p q x) (hy : Ray p q y) : Ray p q (x * y) := by
  obtain ⟨m, r, s, hm, ex⟩ := hx
  obtain ⟨n, u, v, hn, ey⟩ := hy
  refine ⟨m*n, r*n + u*m, s*n + v*m, mul_ne_zero hm hn, ?_⟩
  calc
    (x*y)^(m*n) = (x^m)^n * (y^n)^m := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n m]
    _ = p^(r*n + u*m) * q^(s*n + v*m) := by
      rw [ex, ey, mul_pow, mul_pow, pow_add, pow_add]
      simp only [pow_mul]
      ac_rfl

variable {S : Alphabet} {g : Series}

/-- Each nonzero coefficient has a witness in the same numerator row. -/
theorem rowFactor (a : Effective.Data S g) (j : a.L)
    (hQ : ∀ b ∈ a.Q.support, Ray p q (index S b))
    (b : Expn S) (hb : MvPowerSeries.coeff b (a.U j) ≠ 0) :
    ∃ d ∈ (a.N j).support, ∃ z : ℕ, Ray p q z ∧ index S b = index S d * z := by
  have go (k : ℕ) : ∀ e : Expn S, e.degree = k →
      MvPowerSeries.coeff e (a.U j) ≠ 0 →
      ∃ d ∈ (a.N j).support, ∃ z : ℕ, Ray p q z ∧ index S e = index S d * z := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro e de he
      by_cases hN : e ∈ (a.N j).support
      · exact ⟨e, hN, 1, Ray.one p q, (mul_one _).symm⟩
      have h := congrArg (MvPowerSeries.coeff e) (a.row j)
      rw [MvPowerSeries.coeff_mul, MvPolynomial.coeff_coe] at h
      simp only [MvPolynomial.coeff_coe] at h
      rw [MvPolynomial.notMem_support_iff.mp hN,
        ← add_sum_erase _ _ (show (0, e) ∈ antidiagonal e by simp)] at h
      have rest : (∑ x ∈ (antidiagonal e).erase (0, e),
          a.Q.coeff x.1 * MvPowerSeries.coeff x.2 (a.U j)) ≠ 0 := by
        intro hz
        rw [hz, add_zero] at h
        have h0 : a.Q.coeff 0 ≠ 0 := by
          rw [← MvPolynomial.constantCoeff_eq]
          exact a.unit
        exact mul_ne_zero h0 he h
      obtain ⟨⟨u, v⟩, huv, nz⟩ := exists_ne_zero_of_sum_ne_zero rest
      obtain ⟨hne, mem⟩ := mem_erase.mp huv
      have sum : u + v = e := mem_antidiagonal.mp mem
      have hu : u ≠ 0 := by
        intro hzero
        have hv : v = e := by simpa [hzero] using sum
        exact hne (Prod.ext hzero hv)
      have pos : 0 < u.degree := Nat.pos_of_ne_zero
        (fun hdeg => hu ((Finsupp.degree_eq_zero_iff u).mp hdeg))
      have size := congrArg Finsupp.degree sum
      rw [map_add, de] at size
      have lt : v.degree < k := by omega
      have hqu : u ∈ a.Q.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul nz)
      obtain ⟨d, hd, z, hz, eq⟩ := ih v.degree lt v rfl (right_ne_zero_of_mul nz)
      refine ⟨d, hd, index S u * z, (hQ u hqu).mul hz, ?_⟩
      rw [← sum, indexAdd, eq]
      ac_rfl
  exact go b.degree b rfl hb

/-- The maximum numerator index, enlarged to at least one, works for
the entire finite family, including empty numerator supports. -/
theorem supportOfDenominator {I : Type} [Fintype I] {f : I → Series}
    (a : ∀ i, Effective.Data S (f i))
    (hQ : ∀ i, ∀ b ∈ (a i).Q.support, Ray p q (index S b)) :
    ∃ C : ℕ, 0 < C ∧ ∀ t, Effective.support a t →
      ∃ w m r s : ℕ, w ≤ C ∧ m ≠ 0 ∧ t^m = w^m * p^r * q^s := by
  let bound := fun i : I => univ.sup (fun j : (a i).L =>
    ((a i).N j).support.sup (index S))
  refine ⟨max 1 (univ.sup bound), lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  rintro t ⟨i, j, b, rfl, nz⟩
  obtain ⟨d, hd, z, hz, eq⟩ := rowFactor (a i) j (hQ i) b nz
  have lo : index S d ≤ bound i :=
    (le_sup (f := index S) hd).trans
      (le_sup (f := fun j : (a i).L => ((a i).N j).support.sup (index S)) (mem_univ j))
  obtain ⟨m, r, s, hm, he⟩ := hz
  refine ⟨index S d, m, r, s,
    lo.trans ((le_sup (f := bound) (mem_univ i)).trans (le_max_right _ _)), hm, ?_⟩
  rw [eq, mul_pow, he, mul_assoc]

end BetaI.Denominator
