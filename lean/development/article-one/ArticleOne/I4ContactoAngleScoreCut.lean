import ArticleOne.I4ContactoAngleScore
import ArticleOne.I4ContactoEffectiveTransfer
open ArticleI Real Finset
open scoped Classical
namespace I4Contacto.Angles

theorem scoreAvailable {ι I : Type} [Fintype ι] {S : Alphabet} {f : I → Series}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (data : ∀ i, Effective.Data S (f i))
    {M M₀ H J d : ℕ} (hm : M₀ ≤ M) (pm : 0 < M) (gh : M^2 < H) (hi : H ≤ 4^M)
    (θ : ι → ℝ) (sgn : ι → ℤ → ℤ) (unit : ∀ i x, |sgn i x| ≤ 1) {δ : ℝ} (pd : 0 ≤ δ)
    (test : ∀ a ∈ multipleSet S H M J (Effective.support data),
      ∃ E : Finset ι, E.card ≤ 1 ∧ ∀ i ∉ E, near (θ i) a δ)
    (C : List ℤ) (ran : ∀ j ∈ C, 0 ≤ j ∧ j ≤ H) (nd : C.Nodup)
    (size : (1/16:ℝ)*H ≤ ((M^2:ℕ):ℝ)*C.length) (z : ℤ)
    (margin : ∀ j ∈ C, ∀ h : ℤ, |h| ≤ (M^2:ℕ) → ∀ i n, near (θ i) n (d*δ) →
      sgn i (j+h+n) = sgn i (j+h))
    (top : ∀ j ∈ C, z+2*d ≤ ∑ i, sgn i j)
    (quiet : ∀ j ∈ C, ∀ h : ℤ, h ≠ 0 → |h| ≤ (M^2:ℕ) → (∑ i, sgn i (j+h)) < z-2*d) :
    Effective.Available51 hs data d J M₀ (1/16) H :=
  ⟨M,hm,gh,hi,C,ran,nd,size,⟨Effective.fromSeparation hs sol data pm
    (scoreSeparation θ sgn unit pd test C z margin top quiet)⟩⟩
