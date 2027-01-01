import ArticleOne.I4DispersaRounding
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real
variable {S : Alphabet} {k ι R : Type} [Field k] [CommRing R] [Fintype ι] [DecidableEq ι]
  {p n H b d : ℕ} [CharP k p] [ExpChar k p] {I : Type} [Fintype I]

def saving (d : ℕ) := 2*(d+2)*d+1

structure Numerical (S : Alphabet) (p n H b d : ℕ) (U L : ℝ) where
  hs : PrimeSet S
  hp : p.Prime
  lt : d < p
  hh : 0 < H
  hb : b < p^n
  M : ℝ
  hm : 0 ≤ M
  hM : ∀ i, Real.log (primes S i) ≤ M
  low : (S.card : ℝ)*b*M < U
  start : (S.card : ℝ)*(↑(p^n : ℕ) : ℝ)*M ≤ U
  length : U + (↑(p^n : ℕ) : ℝ)*(saving d * ((S.card : ℝ)*b*M)) ≤ L
  D : ℝ
  hd : 0 ≤ D
  T : ℝ
  δ : ℝ
  A : ℝ
  ha : 1 ≤ A
  cover : L ≤ (↑(p^n : ℕ) : ℝ)*T
  lo : Real.log H-U+D < (↑(p^n : ℕ) : ℝ)*δ
  mid : 2*D < (↑(p^n : ℕ) : ℝ)*δ
  sep : (A+1)*(d+1) ≤ exp D
  top : 2*((H : ℝ)+d*(exp (L-D)+1)) ≤ exp L

theorem actualContact {U L : ℝ} (s : Numerical S p n H b d U L)
    (logGap : ∀ a z, weight (primes S) a ≤ s.T → weight (primes S) z ≤ s.T → a ≠ z →
      s.δ ≤ |weight (primes S) a - weight (primes S) z|)
    (natGap : ∀ a z : S →₀ ℕ, weight (primes S) a ≤ L → weight (primes S) z ≤ L →
      index S z < index S a → (index S a : ℝ)/s.A ≤ (index S a : ℝ)-index S z)
    (sz : (d : Cardinal) ≤ Cardinal.mk k)
    (red : R →+* k) (onto : Function.Surjective red) (emb : R →+* ℂ) (faith : Function.Injective emb)
    (m period : ℕ) (pow : ∀ i : S, (i.val : ZMod m)^period = 1)
    (r : ι → ZMod m) (B : ι → MvPowerSeries S R) (D : MvPolynomial S R)
    (hd : D.coeff 0 = 1) (db : D.totalDegree ≤ b)
    (fixed : ∀ a, D.coeff a ≠ 0 → ∀ i, period ∣ a i)
    (num : ∀ i, ∃ A : MvPolynomial S R, A.totalDegree ≤ b ∧
      (D : MvPowerSeries S R)*B i = A)
    (a : ι → (S →₀ ℕ)) (lo : ∀ i, b < size (a i))
    (nz : red (minor (sections m r B) a).det ≠ 0)
    (t : I → ℕ) (e : I → ι →₀ ℕ) (inj : Function.Injective fun j => (t j,e j))
    (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ d)
    (z : I → ℂ) (hz : z ≠ 0) :
    ∃ i ≤ ⌊exp L⌋₊/2, PowerSeries.coeff i
      (auxiliary (genuine (sections m r B) U emb) t e z) ≠ 0 := by
  let scale : Scale S (⌊exp L⌋₊+1) p n b (saving d) U L :=
    ⟨s.hs,s.hp.pos,cutoffFloor L,s.hb,Nat.succ_pos _,s.M,s.hm,s.hM,s.low,s.start,s.length⟩
  obtain ⟨w⟩ := widthsFloor scale s.hh s.hd s.T s.δ s.cover logGap s.lo s.mid
  obtain ⟨reduced⟩ := reduceSections red m period pow r B D hd db fixed num
    (testMinor red _ a lo nz)
  obtain ⟨hg,hc⟩ := floorSep s.ha s.sep
  exact sectionContact scale w red onto emb faith _ reduced
    (fun x y hx hy le => floorGap (lt_of_lt_of_le zero_lt_one s.ha) le (natGap x y hx hy le))
    hg hc (floorTop s.top) (Nat.lt_succ_of_le (Nat.div_le_self _ _))
    (Nat.lt_succ_self _) s.hp s.lt sz t e inj bounds z hz
end I4Dispersa
