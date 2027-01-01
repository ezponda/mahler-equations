import ArticleOne.I4BaseDominant
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter
open scoped Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {d H p₀ m : ℕ} {ε δ A κ : ℝ} {τ : K →+* ℂ} {α : K}

def Strong (P : SectionBasis B m d) (H q : ℕ) (δ ε κ : ℝ) (τ : K →+* ℂ) (α : K) :=
  ∀ {I : Type} [Fintype I] (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ),
    Box P H q ε t e z →
    exp (-((κ+1)*limit H m δ)) ≤ ‖evaluation P H τ α t e z‖

theorem Strong.nonzero {P : SectionBasis B m d} {q : ℕ} (h : Strong P H q δ ε κ τ α)
    {I : Type} [Fintype I] {t : I → ℕ} {e : I → Fin P.R →₀ ℕ} {z : I → ℤ}
    (f : Box P H q ε t e z) : evaluation P H τ α t e z ≠ 0 :=
  norm_pos_iff.mp ((exp_pos _).trans_le (h _ _ _ f))

theorem uniformFirst (w : Model B) (hs : PrimeSet S) (s : Scheme S p₀) (dp : 0 < δ)
    (ep : 0 < ε) (kp : 0 < κ) (eq : ‖τ α‖ = exp (-κ))
    (small : 3*(nEmb K:ℝ)*ε < κ) {q : ℕ → ℕ} (qs : Subpower s.m q) :
    ∀ᶠ H in atTop, ∀ P : SectionBasis B (s.m H) w.d, ∀ u ≤ q H,
    Holds P H u δ → ∀ {G : ℝ} {β : J → K},
    Evaluated P (lowerCut H (s.m H)) τ α β G → Strong P H u δ ε κ τ α := by
  let c := 3*ε/2
  let b := (nEmb K:ℝ)*c
  have one : (1:ℝ) ≤ nEmb K := by
    exact_mod_cast (show 1 ≤ nEmb K from Fintype.card_pos_iff.mpr ⟨τ.toRatAlgHom⟩)
  have bk : b < κ/2 := by unfold b c; linarith
  have ck : c ≤ κ/2 := (le_mul_of_one_le_left (by unfold c; positivity) one).trans bk.le
  have x := tendsto_exp_atTop.comp
    (s.grow.const_mul_atTop (show 0 < κ-b-c by linarith))
  have y := tendsto_exp_atTop.comp
    (s.grow.const_mul_atTop (show 0 < κ/8 by positivity))
  obtain ⟨a,C,ap,cp,v⟩ := prices w hs
  have z := priceScale s dp cp (half_pos ep) (s.costSmall (Fintype.card J)) qs
  filter_upwards [x.eventually (eventually_ge_atTop (4*(1-‖τ α‖)⁻¹)),
    y.eventually (eventually_ge_atTop (4*(1-exp (-(3*κ/4)))⁻¹)),
    z,s.limits 1 dp,squareBelow s,s.grow.eventually (eventually_ge_atTop 16)]
    with H near far price l sq mp
  intro P u hu ct G β ev I inst t e coeff f
  have r : P.R ≤ cost S (s.m H) (Fintype.card J) :=
    P.count.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
  have hn := (limitBounds l).1
  have mn : 16*(s.m H:ℝ) ≤ limit H (s.m H) δ := by
    apply le_trans (mul_le_mul_of_nonneg_right mp (Nat.cast_nonneg _))
    rw [← pow_two]
    exact_mod_cast sq.trans hn
  exact f.main hs ct ev ap cp v ep kp eq rfl rfl bk.le ck near far rfl
    (l.hh.trans_le hn) mn (price _ r u hu)
end I4Base.First
