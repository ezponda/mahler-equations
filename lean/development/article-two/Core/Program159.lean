import Core.Flat159
import Core.Site159
import Core.Trunc159
import Core.Witt159
noncomputable section
namespace II159
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154.Raw
variable {R : Subring K}

open II157 II119

open II154
variable {T : Tags N G} {d : Pair l j T J}

theorem expandPair {S : Type} [CommRing S] (p r : ℕ) (hp : p ≠ 0) (hr : r ≠ 0)
    (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) (e : p*r = a*b) (F : PowerSeries S) :
    expand p hp (expand r hr F) = expand a ha (expand b hb F) := by
  rw [← expand_mul,← expand_mul]
  congr 2

theorem comb (n : ℕ) (hn : 0 < n) (hq : 2 ≤ q) (e : ℕ) (he : 1 < q*e)
    {S : Type} [CommRing S] (F : PowerSeries S) :
    expand n hn.ne' (expand (q*e) (by omega) F) =
      let m := (if e = 1 ∨ e = l then 1 else e)*n
      let U := expand q (by omega) (expand m (by
        unfold m
        split
        · simpa using hn.ne'
        · exact Nat.mul_ne_zero (by intro h; rw [h,mul_zero] at he; omega) hn.ne') F)
      if e = l then expand l hp.out.ne_zero U else U := by
  dsimp only
  by_cases h : e = l
  · rw [ite_eq_left h,← expand_mul q]
    apply expandPair
    simp [h]
    ring
  · rw [ite_eq_right h]
    apply expandPair
    by_cases h1 : e = 1 <;> simp [h1,h] <;> ring

structure Row (l : ℕ) [Fact l.Prime] (j : K →+* L) [NormedAlgebra ℚ_[l] L]
    (s : Columns l j G) (i : Fin s.count) where
  A : Type
  fin : Fintype A
  seed : PowerSeries (base l j)
  pol : A → Polynomial (base l j)
  branch : A → ℕ
  wire : A → Fin s.count
attribute [instance] Row.fin

variable {s : Columns l j G} {i : Fin s.count}
def Row.run (r : Row l j s i) {S : Type} [CommRing S]
    (f : PowerSeries (base l j) →+* WittVector l S) (y : Fin s.dim → S) :=
  let exp := expand (s.site i) (s.pos i).ne'
  f (exp r.seed) + ∑ e : r.A, (scale l (r.branch e) : WittVector l S) *
    f (exp (r.pol e : PowerSeries (base l j))) *
    (if r.branch e = l then WittVector.frobenius (vec s y (r.wire e)) else vec s y (r.wire e))

def Row.fits (r : Row l j s i) (B : ℕ) :=
  (∃ h p : Polynomial (base l j), h.coeff 0 = 1 ∧ h.natDegree ≤ B ∧ p.natDegree ≤ B ∧
    (h : PowerSeries (base l j)) * r.seed = (p : PowerSeries (base l j))) ∧
    ∀ e, (r.pol e).natDegree ≤ B
