import ArticleOne.I4BasePriceScale
import ArticleOne.I4BaseCauchy
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter
open scoped Classical
variable {K J I : Type} [Field K] [NumberField K] [Fintype J] [Fintype I] {S : Alphabet}
    {B : J → MvPowerSeries S K} {m d H q : ℕ} {ε δ : ℝ}

structure Box (P : SectionBasis B m d) (H q : ℕ) (ε : ℝ)
    (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ) : Prop where
  inj : Function.Injective fun j => (t j,e j)
  bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ q
  aligned : Aligned P.res t e
  small : ∀ j, |(z j:ℝ)| ≤ exp (ε*m)
  nz : z ≠ 0

def series (P : SectionBasis B m d) (H : ℕ) (τ : K →+* ℂ)
    (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ) (n : ℕ) :=
  PowerSeries.coeff n (auxiliary (genuine (cols P) (lowerCut H m) τ) t e (fun j => (z j:ℂ)))

variable {P : SectionBasis B m d} {t : I → ℕ} {e : I → Fin P.R →₀ ℕ} {z : I → ℤ}

theorem Box.order (f : Box P H q ε t e z) (hs : PrimeSet S) (ct : Holds P H q δ)
    (τ : K →+* ℂ) :
    ∃ w ≤ limit H m δ/2, series P H τ t e z w ≠ 0 ∧ m ∣ w ∧
      ∀ i < w+m, i ≠ w → series P H τ t e z i = 0 := by
  apply isolated hs P ct τ t e f.inj f.bounds _ _ f.aligned
  intro b
  exact f.nz (funext fun j => by simpa using congrFun b j)

theorem Box.through (f : Box P H q ε t e z) {a N : ℕ} {C T : ℝ} (ap : 0 < a) (cp : 0 ≤ C)
    (v : Prices C a B) (o : overhead C H P.R q N ≤ T) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ exp T ∧ ∀ n ≤ N, IntegralHouse ((D:K) *
      PowerSeries.coeff n (auxK (column P (lowerCut H m)) t e z)) (ε*m+T) := by
  obtain ⟨l,b⟩ := finiteCost (U := lowerCut H m) cp v N P t e z f.inj f.bounds f.small
  exact ⟨_,pow_pos (pow_pos ap _) _,l.trans (exp_le_exp.mpr o),
    fun n h => (b n h).mono (add_le_add le_rfl o)⟩

theorem Box.point (f : Box P H q ε t e z) {a N : ℕ} {C T : ℝ} (ap : 0 < a) (cp : 0 ≤ C)
    (v : Prices C a B) (o : overhead C H P.R q N ≤ T) (τ : K →+* ℂ) (i : ℕ) (hi : i ≤ N) :
    ‖series P H τ t e z i‖ ≤ exp (ε*m+T) ∧
    (series P H τ t e z i ≠ 0 →
      exp (-(((nEmb K:ℝ)-1)*(ε*m+T)+T)) ≤ ‖series P H τ t e z i‖) := by
  obtain ⟨D,p,l,b⟩ := f.through ap cp v o
  unfold series
  rw [← transfer]
  exact ⟨upper τ (b i hi) p,lower τ (b i hi) p l⟩

theorem evaluated {G : ℝ} {τ : K →+* ℂ} {α : K} {β : J → K}
    (h : Evaluated P (lowerCut H m) τ α β G) (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ) :
    HasSum (fun n => series P H τ t e z n * τ α ^ n)
      (plug (value (cols P) (lowerCut H m) τ α) (τ α) t e (fun j => (z j:ℂ))) := by
  apply plugSum
  intro i
  exact ⟨by simp only [genuine,PowerSeries.coeff_mk]; exact (h.1 i).1,h.hasSum i⟩
end I4Base.First
