import ArticleOne.I4BaseNormFixed
import ArticleOne.I4BaseNormDegree
noncomputable section
namespace I4Base.Norm
open ArticleI Finset
open scoped Classical
variable {σ R ι : Type} [CommRing R] [DecidableEq σ] [Fintype σ]

def modExp (σ : Type) (b : ℕ) : (σ →₀ ℕ) →+ (σ → ZMod b) where
  toFun a i := a i
  map_zero' := by ext; simp
  map_add' a c := by ext; simp

def den (b : ℕ) [NeZero b] (D : MvPolynomial σ R) := (mat (modExp σ b) D).det

def num (b : ℕ) [NeZero b] (D N : MvPolynomial σ R) := liftNum (modExp σ b) D N

theorem fixed (b : ℕ) [NeZero b] (D : MvPolynomial σ R) (a : σ →₀ ℕ)
    (h : (den b D).coeff a ≠ 0) (i : σ) : b ∣ a i :=
  (ZMod.natCast_eq_zero_iff _ _).mp (congrFun (invariant (modExp σ b) D a h) i)

theorem clears (b : ℕ) [NeZero b] (D N : MvPolynomial σ R)
    (B : MvPowerSeries σ R) (h : (D : MvPowerSeries σ R)*B = N) :
    (den b D : MvPowerSeries σ R)*B = num b D N := by
  unfold den num
  rw [divisible,numerator (modExp σ b) D N,MvPolynomial.coe_mul,MvPolynomial.coe_mul,← h]
  ring

theorem common (b : ℕ) [NeZero b] {d : ℕ} (D : MvPolynomial σ R)
    (hd : D.coeff 0 = 1) (dd : D.totalDegree ≤ d)
    (B : ι → MvPowerSeries σ R)
    (h : ∀ i, ∃ N : MvPolynomial σ R, N.totalDegree ≤ d ∧ (D : MvPowerSeries σ R)*B i = N) :
    (den b D).coeff 0 = 1 ∧ (den b D).totalDegree ≤ b^Fintype.card σ*d ∧
    (∀ a, (den b D).coeff a ≠ 0 → ∀ i, b ∣ a i) ∧
    ∀ i, ∃ A : MvPolynomial σ R, A.totalDegree ≤ b^Fintype.card σ*d ∧
      (den b D : MvPowerSeries σ R)*B i = A := by
  have card : Fintype.card (σ → ZMod b) = b^Fintype.card σ := by
    rw [Fintype.card_fun,ZMod.card]
  rw [← card]
  refine ⟨normalized _ D hd,(bounds (modExp σ b) dd dd).1,fixed b D,?_⟩
  intro i
  obtain ⟨N,t,e⟩ := h i
  exact ⟨num b D N,(bounds (modExp σ b) dd t).2,clears b D N (B i) e⟩
end I4Base.Norm
