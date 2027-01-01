import WindowNearRecovery
import WindowFilterIsolation

/-! Recovering the divisor of an exterior regular occurrence from the sieve. -/
namespace ArticleI.Manuscript
open Finset
open scoped Classical

/-- Adjoining the conductor increases the reduced quotient by at most
the conductor itself. -/
theorem windowConductorQuotient (s Q f : ℕ) (hs : 0 < s) (hf : 0 < f) :
    (f*s) / (f*s).gcd Q ≤ f * (s / s.gcd Q) := by
  let g := s.gcd Q
  have gPos : 0 < g := Nat.gcd_pos_of_pos_left Q hs
  have divides : g ∣ (f*s).gcd Q :=
    Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left s Q) _) (Nat.gcd_dvd_right s Q)
  have size := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left Q (Nat.mul_pos hf hs)) divides
  have fact : (f*s)/g = f*(s/g) := by
    have mul := Nat.mul_div_cancel' (Nat.gcd_dvd_left s Q)
    calc
      _ = (f*(g*(s/g)))/g := by rw [mul]
      _ = _ := by
        rw [show f*(g*(s/g)) = (f*(s/g))*g by ac_rfl,Nat.mul_div_cancel _ gPos]
  exact (Nat.div_le_div_left size gPos).trans_eq fact

/-- The arithmetic conclusion of the congruence sieve followed by the
near-box cover. Exteriority refers to the conductor times the dilation. -/
theorem windowExteriorRegularDivisor (S : Alphabet) (hs : PrimeSet S) (a : S →₀ ℕ)
    (pad : S → ℕ) (s f H A t u : ℕ) (sp : 0 < s) (fp : 0 < f)
    (smooth : (f*s).primeFactors ⊆ S)
    (padded : ∀ q : S, H < q.val^(pad q+1))
    (exterior : ∀ p : S, 0 < a p → ¬ f*s ∣ nearWindowBox S a p pad)
    (sieve : H < f * (s / s.gcd (index S a)) → ¬ u*index S a ≡ A [MOD s])
    (identity : u * index S a = A+t*s) :
    index S a ∣ f*s := by
  have mod : u*index S a ≡ A [MOD s] := by
    rw [identity]
    exact (Nat.ModEq.refl A).add (show t*s ≡ 0 [MOD s] by simp [Nat.ModEq])
  have small : f * (s / s.gcd (index S a)) ≤ H := le_of_not_gt (fun h => sieve h mod)
  by_contra absent
  obtain ⟨p,hp,h⟩ := nearWindowBox_covers S hs a pad (f*s) H (Nat.mul_pos fp sp)
    smooth padded ((windowConductorQuotient s (index S a) f sp fp).trans small) absent
  exact exterior p hp h

end ArticleI.Manuscript
