import WindowSieve
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat

/-! Uniform count of smooth dilations in the reciprocal window sieve. -/
namespace ArticleI.Manuscript
open Finset

/-- Count by the exponents at the given primes, with no restriction on the
size of the alphabet. Empty alphabets and the index one are included. -/
theorem smoothDilationCard (S T : Finset ℕ) (H : ℕ)
    (support : ∀ s ∈ T, s.primeFactors ⊆ S)
    (bounds : ∀ s ∈ T, 0 < s ∧ s < 2^H) :
    T.card ≤ H^S.card := by
  let code (s : T) (p : S) : Fin H := ⟨s.val.factorization p, by
    have facts := bounds s s.property
    by_cases h : s.val.factorization p = 0
    · have hp := facts.1
      rw [h]
      by_contra hn
      have hz : H = 0 := by omega
      simp [hz] at facts
      omega
    · have pr : p.val.Prime :=
        Nat.prime_of_mem_primeFactors (by simpa using Finsupp.mem_support_iff.mpr h)
      have dv := (pr.pow_dvd_iff_le_factorization facts.1.ne').mpr
        (le_rfl : s.val.factorization p ≤ s.val.factorization p)
      have small : 2^s.val.factorization p ≤ s.val :=
        (Nat.pow_le_pow_left pr.two_le _).trans (Nat.le_of_dvd facts.1 dv)
      exact lt_of_not_ge (fun ge => facts.2.not_ge
        ((Nat.pow_le_pow_right (by decide : 0 < 2) ge).trans small))⟩
  have inj : Function.Injective code := by
    intro s t eq
    have f : s.val.factorization = t.val.factorization := by
      ext p
      by_cases h : p ∈ S
      · exact congrArg Fin.val (congrFun eq ⟨p,h⟩)
      · have zero (u : T) : u.val.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          simpa using (fun a => h (support u u.property a) : p ∉ u.val.primeFactors)
        rw [zero s,zero t]
    apply Subtype.ext
    have val := congrArg (fun z : ℕ →₀ ℕ => z.prod (· ^ ·)) f
    simpa [Nat.prod_factorization_pow_eq_self (bounds s s.property).1.ne',
      Nat.prod_factorization_pow_eq_self (bounds t t.property).1.ne'] using val
  simpa using Fintype.card_le_of_injective code inj

/-- All displacements with at most one degree per labelled position.
The set may include degrees absent from the filters, which only enlarge
the exclusions. -/
def boundedShifts (n d : ℕ) (H : Fin n → ℕ) : Finset ℕ :=
  univ.image fun e : Fin n → Fin (d+1) => ∑ i, (e i).val * H i

theorem boundedShiftsCard (n d : ℕ) (H : Fin n → ℕ) :
    (boundedShifts n d H).card ≤ (d+1)^n := by
  have b : (boundedShifts n d H).card ≤ (univ : Finset (Fin n → Fin (d+1))).card :=
    card_image_le
  simpa using b

theorem mem_boundedShifts (n d : ℕ) (H e : Fin n → ℕ) (cap : ∀ i, e i ≤ d) :
    (∑ i, e i * H i) ∈ boundedShifts n d H :=
  mem_image.mpr ⟨fun i => ⟨e i,Nat.lt_succ_of_le (cap i)⟩,mem_univ _,rfl⟩

/-- At one scale the polynomial count of dilations and the bounded number
of filter shifts give the same grid of admissible multiplier samples
used by the interpolation. The lower bounds on the interval widths are
explicit and precede the choice of points. -/
theorem selectSmoothProgressions {ι : Type} (Q B R m n d K : ℕ)
    (hQ : 0 < Q) (hR : 0 < R) (hm : 0 < m)
    (H : Fin n → ℕ) (S T : Finset ℕ) (lo hi r : ι → ℕ)
    (support : ∀ s ∈ T, s.primeFactors ⊆ S)
    (bounds : ∀ s ∈ T, 0 < s ∧ s < 2^K)
    (wide : ∀ j, lo j + m*(((d+1)^n * K^S.card)*(B+((hi j-lo j)/R+1))+3) ≤ hi j) :
    ∃ u : ι → ℕ, ∀ j, u j ∈ Icc (lo j) (hi j) ∧ u j ≡ r j [MOD m] ∧
      ∀ e : Fin n → ℕ, (∀ i, e i ≤ d) → ∀ s ∈ T,
        (∀ t ∈ Icc 1 B, u j*Q ≠ (∑ i, e i*H i)+t*s) ∧
        (R ≤ s/s.gcd Q → ¬ u j*Q ≡ (∑ i, e i*H i) [MOD s]) := by
  let pairs := boundedShifts n d H ×ˢ T
  have cp : pairs.card ≤ (d+1)^n * K^S.card := by
    rw [show pairs.card = (boundedShifts n d H).card*T.card from card_product _ _]
    exact Nat.mul_le_mul (boundedShiftsCard n d H) (smoothDilationCard S T K support bounds)
  have fine (j : ι) : lo j + m*(pairs.card*(B+((hi j-lo j)/R+1))+3) ≤ hi j :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left m (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ cp) 3)) (lo j)).trans (wide j)
  obtain ⟨u,hu⟩ := selectWindowProgressions Q B R m hQ hR hm pairs lo hi r
    (fun p hp => (bounds _ (mem_product.mp hp).2).1) fine
  exact ⟨u,fun j => ⟨(hu j).1,(hu j).2.1,fun e cap s hs =>
    (hu j).2.2 ((∑ i, e i*H i),s) (mem_product.mpr ⟨mem_boundedShifts n d H e cap,hs⟩)⟩⟩

end ArticleI.Manuscript
