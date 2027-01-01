import ArticleOne.I4DispersaParameters
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real
variable {S : Alphabet} {k ι R : Type} [Field k] [CommRing R] [Fintype ι] [DecidableEq ι]
  {p H b d C m : ℕ} [CharP k p] [ExpChar k p] {I : Type} [Fintype I] {U L M δ : ℝ}

theorem enough (k : Type) [Field k] [CharP k p] (lt : d < p) :
    (d : Cardinal) ≤ Cardinal.mk k := by
  let f (i : Fin d) : k := i.val
  have inj : Function.Injective f := by
    have step (i j : Fin d) (eq : f i = f j) (h : i < j) : False := by
      have z : ((↑(j.val-i.val) : k)) = 0 := by
        rw [Nat.cast_sub h.le]
        exact sub_eq_zero.mpr eq.symm
      have le := Nat.le_of_dvd (show 0 < j.val-i.val by omega) ((CharP.cast_eq_zero_iff k p _).mp z)
      omega
    intro i j e
    exact le_antisymm (le_of_not_gt (step j i e.symm)) (le_of_not_gt (step i j e))
  simpa using Cardinal.mk_le_of_injective inj

def SmoothGaps (S : Alphabet) (C : ℕ) (X : ℝ) :=
  ∀ T : ℝ, X ≤ T → ∀ a z : S →₀ ℕ, weight (primes S) a ≤ T → weight (primes S) z ≤ T →
    (a ≠ z → 1/T^C ≤ |weight (primes S) a - weight (primes S) z|) ∧
    (index S z < index S a → (index S a : ℝ)/T^C ≤ (index S a : ℝ)-index S z)

theorem contactAtScale (hs : PrimeSet S) (hp : p.Prime) (lt : d < p) (hh : 0 < H)
    (hm : (1:ℝ) ≤ m) (hδ : 0 ≤ δ) (small : δ*((C : ℝ)+1) ≤ 1/5)
    (hM : 0 ≤ M) (mp : ∀ i, Real.log (primes S i) ≤ M)
    (sm : 14*S.card*M ≤ (m : ℝ)^(δ/8)) (large : 16 ≤ (m : ℝ)^(δ/8))
    (db : (b : ℝ) ≤ (m : ℝ)^(δ/8)) (prime : (p : ℝ) ≤ (m : ℝ)^(δ/8))
    (scale : (m : ℝ)^(9/20 : ℝ) ≤ L) (upper : L ≤ 2*(m : ℝ)^(1/2 : ℝ))
    (u : U = log H-(m : ℝ)^(1/10 : ℝ)) (l : L = log H + (m : ℝ)^(1/2-δ/2))
    (half : L ≤ 2*U) (starBound : star C L ≤ (m : ℝ)^(1/10 : ℝ))
    (gaps : SmoothGaps S C ((m : ℝ)^δ))
    (red : R →+* k) (onto : Function.Surjective red) (emb : R →+* ℂ) (faith : Function.Injective emb)
    (period : ℕ) (pow : ∀ i : S, (i.val : ZMod m)^period = 1)
    (r : ι → ZMod m) (B : ι → MvPowerSeries S R) (D : MvPolynomial S R)
    (hd : D.coeff 0 = 1) (degreeD : D.totalDegree ≤ b)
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
  obtain ⟨n,s,ha,ht,he,_,qlo,_⟩ :=
    parameters hs hp lt hh hm hδ small hM mp sm large db prime scale upper u l half starBound
  have pos : 0 < (↑(p^n : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos n
  have low : (m : ℝ)^δ ≤ s.T := by
    rw [ht,le_div_iff₀ pos,mul_comm]
    exact qlo
  have lowL : (m : ℝ)^δ ≤ L := by
    have e : (1:ℝ) ≤ (↑(p^n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n hp.ne_zero)
    exact le_trans (le_mul_of_one_le_left (by positivity) e) qlo
  refine actualContact s ?_ ?_ (enough k lt) red onto emb faith m period pow r B D hd degreeD
    fixed num a lo nz t e inj bounds z hz
  · intro x y hx hy
    rw [he]
    exact (gaps s.T low x y hx hy).1
  · intro x y hx hy
    rw [ha]
    exact (gaps L lowL x y hx hy).2
end I4Dispersa
