import ArticleOne.I4BaseModuli
import ArticleOne.I4DispersaReady
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI Real Filter I4Base.Moduli
variable {S : Alphabet} {p₀ H m b p C : ℕ} {M δ A X : ℝ}

def ContactFor (S : Alphabet) (H m b p : ℕ) (δ : ℝ) : Prop :=
  ∀ {k ι R I : Type} [Field k] [CommRing R] [Fintype ι] [DecidableEq ι]
    [CharP k p] [ExpChar k p] [Fintype I] (d : ℕ) (hp : p.Prime) (lt : d < p)
    (red : R →+* k) (onto : Function.Surjective red) (emb : R →+* ℂ) (faith : Function.Injective emb)
    (r : ι → ZMod m) (B : ι → MvPowerSeries S R) (D : MvPolynomial S R)
    (hd : D.coeff 0 = 1) (degreeD : D.totalDegree ≤ b)
    (fixed : ∀ a, D.coeff a ≠ 0 → ∀ i, period m ∣ a i)
    (num : ∀ i, ∃ A : MvPolynomial S R, A.totalDegree ≤ b ∧
      (D : MvPowerSeries S R)*B i = A)
    (a : ι → (S →₀ ℕ)) (lo : ∀ i, b < size (a i))
    (nz : red (minor (sections m r B) a).det ≠ 0)
    (t : I → ℕ) (e : I → ι →₀ ℕ) (inj : Function.Injective fun j => (t j,e j))
    (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ d)
    (z : I → ℂ) (hz : z ≠ 0),
    ∃ i ≤ ⌊exp (upperCut H m δ)⌋₊/2, PowerSeries.coeff i
      (auxiliary (genuine (sections m r B) (lowerCut H m) emb) t e z) ≠ 0

theorem Ready.contact (h : Ready S H m b p C M δ) (hs : PrimeSet S)
    (hδ : 0 ≤ δ) (small : δ*((C : ℝ)+1) ≤ 1/5)
    (hM : 0 ≤ M) (mp : ∀ i, Real.log (primes S i) ≤ M) :
    ContactFor S H m b p δ := by
  intro k ι R I _ _ _ _ _ _ _ d hp lt red onto emb faith r B D hd degreeD fixed num a lo nz t e inj bounds z hz
  have l := h.limits
  exact contactAtScale hs hp lt l.hh l.hm hδ small hM mp h.sm h.large h.db h.prime
    l.scale l.upper rfl rfl l.half l.starBound h.gaps red onto emb faith (period m) h.pow
    r B D hd degreeD fixed num a lo nz t e inj bounds z hz

theorem eventualContact (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LinearLogs S A X) (ha : 0 ≤ A) (hc : 2*A ≤ C)
    (hM : 0 ≤ M) (mp : ∀ i, Real.log (primes S i) ≤ M)
    (hd : 0 < δ) (small : δ*((C : ℝ)+2) ≤ 1/5) :
    ∃ s : Scheme S p₀, ∀ b p : ℕ → ℕ, Subpower s.m b → Subpower s.m p →
      ∀ᶠ H in atTop, ContactFor S H (s.m H) (b H) (p H) δ ∧
        ∃ T : Finset (ZMod (s.m H)), (T.card : ℝ) ≤ (s.m H : ℝ)^(δ/8) ∧
          ∀ n : ℕ, Smooth S n → (n : ZMod (s.m H)) ∈ T := by
  obtain ⟨s,h⟩ := uniformReady hs hp out logs ha hc M hd
  refine ⟨s,fun b p db pr => ?_⟩
  filter_upwards [h b p db pr] with H ready
  exact ⟨ready.contact hs hd.le (by push_cast; linarith) hM mp,ready.occupied⟩
end I4Dispersa
