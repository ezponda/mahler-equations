import ArticleIFrozen
import Mathlib.NumberTheory.Chebyshev
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset Filter Real
open scoped Classical

abbrev period (m : ℕ) := Monoid.exponent (ZMod m)ˣ

def Residues (S : Alphabet) (m : ℕ) :=
  ∃ R : Finset (ZMod m), R.card ≤ period m ^ S.card ∧
    ∀ a : S →₀ ℕ, (index S a : ZMod m) ∈ R

structure Good (S : Alphabet) (p : ℕ) (M ε : ℝ) (m : ℕ) : Prop where
  pos : 0 < m
  lower : M ≤ m
  upper : (m:ℝ) < p*M
  coprime : ∀ q ∈ S, Nat.Coprime q m
  period_pos : 0 < period m
  small : (period m : ℝ) ≤ (m : ℝ)^ε
  residues : Residues S m

def SparseModuli (S : Alphabet) (p : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∃ m, Good S p M ε m

theorem periodPos {m : ℕ} (hm : 0 < m) : 0 < period m := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

theorem reducePower {m q : ℕ} (h : Nat.Coprime q m) (n : ℕ) :
    (q : ZMod m)^n = (q : ZMod m)^(n % period m) := by
  have e := congrArg (fun u : (ZMod m)ˣ => (u : ZMod m))
    (Monoid.pow_eq_mod_exponent (n := n) (ZMod.unitOfCoprime q h))
  simpa only [Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime] using e

theorem residues {S : Alphabet} {m : ℕ} (hm : 0 < m) (h : ∀ q ∈ S, Nat.Coprime q m) :
    Residues S m := by
  let F (a : S → Fin (period m)) := ∏ q : S, (q.val : ZMod m)^(a q).val
  refine ⟨univ.image F,card_image_le.trans ?_,?_⟩
  · simp
  intro a
  refine mem_image.mpr ⟨fun q => ⟨a q % period m,Nat.mod_lt _ (periodPos hm)⟩,mem_univ _,?_⟩
  rw [index,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro q _
  rw [Nat.cast_pow]
  exact (reducePower (h _ q.property) _).symm

theorem residues_smooth {S : Alphabet} {m : ℕ} (h : Residues S m) :
    ∃ R : Finset (ZMod m), R.card ≤ period m ^ S.card ∧
      ∀ n : ℕ, Smooth S n → (n : ZMod m) ∈ R := by
  obtain ⟨R,b,a⟩ := h
  exact ⟨R,b,by rintro _ ⟨i,rfl⟩; exact a i⟩

def factors (T : Alphabet) (n : ℕ) := (Ioc 0 n).filter (fun p => Nat.Prime p ∧ p ∉ T)
def base (T : Alphabet) (n : ℕ) := ∏ q ∈ factors T n, q
def cost (T : Alphabet) (n : ℕ) := (factors T n).lcm (fun q => q-1)

theorem primeFactors (T : Alphabet) (n : ℕ) : PrimeSet (factors T n) :=
  fun _ h => (mem_filter.mp h).2.1

theorem basePos (T : Alphabet) (n : ℕ) : 0 < base T n :=
  Finset.prod_pos fun q h => (primeFactors T n q h).pos

theorem costPos (T : Alphabet) (n : ℕ) : 0 < cost T n :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun q h =>
    (Nat.sub_pos_of_lt (primeFactors T n q h).one_lt).ne')

theorem avoid {q : ℕ} (hq : q.Prime) {T : Alphabet} (h : q ∈ T) (n : ℕ) :
    Nat.Coprime q (base T n) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro r hr
  apply (Nat.coprime_primes hq (primeFactors T n r hr)).mpr
  exact fun e => (mem_filter.mp hr).2.2 (e ▸ h)

theorem unitPow {d a b : ℕ} (h : Nat.Coprime a d) (hb : d.totient ∣ b) :
    a ^ b ≡ 1 [MOD d] := by
  obtain ⟨c,rfl⟩ := hb
  simpa [pow_mul] using (Nat.ModEq.pow_totient h).pow c

theorem productPow {A : Alphabet} (ha : PrimeSet A) {x b : ℕ}
    (hx : Nat.Coprime x (∏ q ∈ A, q)) (hb : ∀ q ∈ A, q-1 ∣ b) :
    x ^ b ≡ 1 [MOD ∏ q ∈ A, q] := by
  induction A using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p A hp ih =>
    have pr := ha p (mem_insert_self _ _)
    have rest : PrimeSet A := fun q h => ha q (mem_insert_of_mem h)
    have co : Nat.Coprime p (∏ q ∈ A, q) := Nat.coprime_prod_right_iff.mpr fun q h =>
      (Nat.coprime_primes pr (rest q h)).mpr (fun e => hp (e ▸ h))
    rw [prod_insert hp] at hx ⊢
    rw [← Nat.modEq_and_modEq_iff_modEq_mul co]
    exact ⟨unitPow (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hx)
      (by rw [Nat.totient_prime pr]; exact hb p (mem_insert_self _ _)),
      ih rest (Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hx) (fun q h => hb q (mem_insert_of_mem h))⟩

theorem periodBound {T : Alphabet} {p : ℕ} (hp : p.Prime) (ht : p ∈ T) (n k : ℕ) :
    period (base T n * p^k) ≤ cost T n * p^k := by
  have h := pow_pos hp.pos k
  let _ : NeZero (base T n * p^k) := ⟨(mul_pos (basePos T n) h).ne'⟩
  refine le_trans (Monoid.exponent_min' (cost T n * (p^k).totient)
    (mul_pos (costPos T n) (Nat.totient_pos.mpr h)) ?_) (Nat.mul_le_mul_left _ (Nat.totient_le _))
  intro u
  have c := ZMod.val_coe_unit_coprime u
  have a := Nat.Coprime.of_dvd_right (dvd_mul_right _ _) c
  have b := Nat.Coprime.of_dvd_right (dvd_mul_left _ _) c
  have e := (Nat.modEq_and_modEq_iff_modEq_mul ((avoid hp ht n).pow_left k |>.symm)).mp
    (And.intro (productPow (primeFactors T n) a
      (fun q hq => dvd_mul_of_dvd_left (show q-1 ∣ cost T n from Finset.dvd_lcm hq) (p^k).totient))
      (unitPow b (dvd_mul_left _ _)))
  apply Units.ext
  simpa only [Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_one,Units.val_pow_eq_pow_val,Units.val_one]
    using (ZMod.natCast_eq_natCast_iff _ _ _).mpr e
end I4Base.Moduli
