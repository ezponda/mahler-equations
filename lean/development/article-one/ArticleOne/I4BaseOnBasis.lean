import ArticleOne.I4BaseReduction
import ArticleOne.I4DispersaCutBasis
import ArticleOne.I4DispersaSameScheme
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {a p₀ d : ℕ} {S : Alphabet}
    {q : ℕ → ℕ} {B : J → MvPowerSeries S K}

theorem onBasis (s : Scheme S p₀) (small : Subpower s.m q)
    (ha : 0 < a) (D : MvPolynomial S (Away K a)) (hd : D.coeff 0 = 1)
    (F : J → MvPowerSeries S (Away K a))
    (h : ∀ i, ∃ N : MvPolynomial S (Away K a), (D : MvPowerSeries S (Away K a))*F i = N)
    (f : Away K a →+* K) (link : ∀ i, MvPowerSeries.map f (F i) = B i)
    (bas : ∀ᶠ H in atTop, Nonempty (SectionBasis B (s.m H) d)) :
    ∃ p : ℕ → ℕ, Subpower s.m p ∧ ∀ᶠ H in atTop, (p H).Prime ∧ q H < p H ∧
      ¬ p H ∣ a ∧ ∃ P : SectionBasis B (s.m H) d, Nonempty (Residual K a (p H)
        (minor (sections (s.m H) P.res (F ∘ P.src)) P.row).det) := by
  obtain ⟨n,t⟩ := eventually_atTop.1 bas
  let m := fun H => s.m (max n H)
  have eq : ∀ᶠ H in atTop, m H = s.m H := by
    filter_upwards [eventually_ge_atTop n] with H hH
    simp [m,hH]
  have gr : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eq,s.grow.eventually (eventually_ge_atTop (N:ℝ))] with H e l
    rw [e]; exact_mod_cast l
  have move (v : ℕ → ℕ) (u : Subpower s.m v) : Subpower m v := by
    intro ε he
    filter_upwards [eq,u ε he] with H e l
    rw [e]; exact l
  let P (H : ℕ) : SectionBasis B (m H) d := (t (max n H) (le_max_left _ _)).some
  have rank : Subpower m (fun H => Fintype.card (Fin (P H).R)) := by
    intro ε he
    filter_upwards [eq,s.costSmall (Fintype.card J) ε he] with H e l
    rw [Fintype.card_fin]
    have b : (P H).R ≤ cost S (m H) (Fintype.card J) :=
      (P H).count.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
    apply le_trans (Nat.cast_le.mpr b)
    rw [e]; exact l
  have hi : ∀ᶠ H in atTop, ∀ i, size ((P H).row i) ≤ 2*cost S (s.m H) d := by
    filter_upwards [eq] with H e i
    rw [← e]; exact ((P H).rangeRow i).2
  obtain ⟨p,sp,r⟩ := minorPrime gr (move _ small) (move _ (s.costSmall d)) rank ha D hd F h
    (fun H => (P H).src) (fun H => (P H).res) (fun H => (P H).row) hi
    (Eventually.of_forall fun H => (P H).integralMinor f F link)
  refine ⟨p,?_,?_⟩
  · intro ε he
    filter_upwards [eq,sp ε he] with H e l
    rw [← e]; exact l
  · filter_upwards [eq,r] with H e l
    rw [← e]
    exact ⟨l.1,l.2.1,l.2.2.1,P H,l.2.2.2⟩
end I4Base.Reduction
