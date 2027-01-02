import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.PascalMultinomial

/-!
# The displayed series of Theorem 14.1, indexed by triples

`CandidateI.PascalMultinomial.pascal_two_thirds_series` indexes the series by
`e : {2,3,5} →₀ ℕ`. Here the same series is indexed by triples `(a, b, c)` as printed:
`G_{2,3,5}(2/3) = ∑_{a,b,c ≥ 0} (a+b+c)!/(a! b! c!) (2/3)^{2^a 3^b 5^c}` (the quotient of natural
numbers is exact), and its sum is transcendental (Matveev's bound supplied by `Port103.realQ`).
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base Finset
open scoped Classical

namespace CandidateI.PascalTriple

noncomputable section

local notation "T" => I4Dispersa.threePrimes.val

def p2 : T := ⟨2, by decide⟩
def p3 : T := ⟨3, by decide⟩
def p5 : T := ⟨5, by decide⟩

theorem cases (p : T) : p = p2 ∨ p = p3 ∨ p = p5 := by
  obtain ⟨n, hn⟩ := p
  have : n = 2 ∨ n = 3 ∨ n = 5 := by
    simpa [I4Dispersa.threePrimes] using hn
  rcases this with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem univ_eq : (univ : Finset T) = {p2, p3, p5} := by
  ext p
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  exact cases p

theorem prod_three {M : Type} [CommMonoid M] (g : T → M) : ∏ p : T, g p = g p2 * (g p3 * g p5) := by
  rw [univ_eq, prod_insert (by decide), prod_insert (by decide), prod_singleton]

theorem sum_three (g : T → ℕ) : ∑ p : T, g p = g p2 + (g p3 + g p5) := by
  rw [univ_eq, sum_insert (by decide), sum_insert (by decide), sum_singleton]

/-- Triples of exponents and finitely supported exponent vectors on `{2,3,5}`. -/
def triples : ℕ × ℕ × ℕ ≃ (T →₀ ℕ) where
  toFun t := Finsupp.equivFunOnFinite.symm
    (fun p : T => if p = p2 then t.1 else if p = p3 then t.2.1 else t.2.2)
  invFun e := (e p2, e p3, e p5)
  left_inv t := by
    obtain ⟨a, b, c⟩ := t
    simp [Finsupp.equivFunOnFinite, p2, p3, p5]
  right_inv e := by
    ext p
    rcases cases p with rfl | rfl | rfl <;> simp [Finsupp.equivFunOnFinite, p2, p3, p5]

theorem triples_apply (t : ℕ × ℕ × ℕ) :
    triples t p2 = t.1 ∧ triples t p3 = t.2.1 ∧ triples t p5 = t.2.2 := by
  simp [triples, Finsupp.equivFunOnFinite, p2, p3, p5]

/-- **The displayed series of Theorem 14.1, as printed**: in the given complex embedding,
`G_{2,3,5}(2/3) = ∑_{a,b,c ≥ 0} (a+b+c)!/(a! b! c!) (2/3)^{2^a 3^b 5^c}`. -/
theorem pascal_two_thirds_triples :
    HasSum (fun t : ℕ × ℕ × ℕ =>
        (((t.1 + t.2.1 + t.2.2).factorial / (t.1.factorial * t.2.1.factorial * t.2.2.factorial) : ℕ) : ℂ) *
          (2/3 : ℂ) ^ (2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2))
      (germ (I4Dispersa.sparsePascalSeries I4Dispersa.threePrimes) (embed (2/3))) := by
  have h := CandidateI.PascalMultinomial.pascal_two_thirds_series
  rw [← triples.hasSum_iff] at h
  convert h using 1
  funext t
  obtain ⟨h2, h3, h5⟩ := triples_apply t
  simp only [Function.comp, Nat.multinomial, index, sum_three, prod_three, h2, h3, h5, add_assoc,
    mul_assoc]
  rfl

/-- **Theorem 14.1, the example as printed**: the sum
`∑_{a,b,c ≥ 0} (a+b+c)!/(a! b! c!) (2/3)^{2^a 3^b 5^c}` is transcendental. -/
theorem triples_transcendental [ExternalInput.Logarithms] :
    Transcendental K (∑' t : ℕ × ℕ × ℕ,
      (((t.1 + t.2.1 + t.2.2).factorial / (t.1.factorial * t.2.1.factorial * t.2.2.factorial) : ℕ) : ℂ) *
        (2/3 : ℂ) ^ (2 ^ t.1 * 3 ^ t.2.1 * 5 ^ t.2.2)) := by
  rw [pascal_two_thirds_triples.tsum_eq]
  exact CandidateI.NamedCompositions.pascalTwoThirds

end

end CandidateI.PascalTriple
