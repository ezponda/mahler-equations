import Mathlib.Data.Nat.Factorization.Basic

/-! Local divisibility for the near boxes in §4.1. -/
namespace ArticleI.Manuscript

/-- If a dilation lacks a prime power of the target and its quotient by
the common factor is small, the near box at that prime covers it. -/
theorem nearBoxCovers (S : Finset ℕ) (Q r p H L : ℕ)
    (Qpos : Q ≠ 0) (rpos : r ≠ 0) (Hpos : H ≠ 0)
    (smooth : r.primeFactors ⊆ S)
    (missing : r.factorization p < Q.factorization p)
    (padding : ℕ → ℕ)
    (atPrime : H.factorization p = Q.factorization p-1)
    (atOthers : ∀ q ∈ S, q ≠ p → H.factorization q = Q.factorization q + padding q)
    (padded : ∀ q ∈ S, L < q^(padding q+1))
    (small : r / r.gcd Q ≤ L) :
    r ∣ H := by
  apply (Nat.factorization_le_iff_dvd rpos Hpos).mp
  intro q
  by_cases eq : q = p
  · subst q
    rw [atPrime]
    omega
  by_cases h : q ∈ S
  · rw [atOthers q h eq]
    by_contra no
    have pr : q.Prime := Nat.prime_of_mem_primeFactors
      (by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        intro hz
        exact no (by rw [hz]; exact Nat.zero_le _))
    have z : r / r.gcd Q ≠ 0 :=
      (Nat.div_pos (Nat.gcd_le_left Q (Nat.pos_of_ne_zero rpos))
        (Nat.gcd_pos_of_pos_left Q (Nat.pos_of_ne_zero rpos))).ne'
    have fact : (r/r.gcd Q).factorization q = r.factorization q -
        min (r.factorization q) (Q.factorization q) := by
      rw [Nat.factorization_div (Nat.gcd_dvd_left _ _), Nat.factorization_gcd rpos Qpos]
      rfl
    have power : padding q+1 ≤ (r/r.gcd Q).factorization q := by
      rw [fact]
      omega
    exact (padded q h).not_ge ((Nat.le_of_dvd (Nat.pos_of_ne_zero z)
      ((pr.pow_dvd_iff_le_factorization z).mpr power)).trans small)
  · have zero : r.factorization q = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa using (fun he => h (smooth he) : q ∉ r.primeFactors)
    rw [zero]
    exact Nat.zero_le _

end ArticleI.Manuscript
