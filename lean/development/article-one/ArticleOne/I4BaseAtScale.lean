import ArticleOne.I4BaseFirstWitness
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter MvPolynomial Asymptotics
open I4Dispersa.Boxes
open scoped Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] [Nonempty J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {p₀ : ℕ} {ε κ : ℝ} {τ : K →+* ℂ} {α : K}

theorem eventualLe {E : ℕ → ℝ} (h : E =o[atTop] (fun H => (H:ℝ))) :
    ∀ᶠ H in atTop, E H ≤ H := by
  filter_upwards [h.def one_pos] with H t
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_eq_abs] at t
  exact (le_abs_self _).trans t

theorem measureScale (w : Model B) (hs : PrimeSet S) (hp : p₀.Prime) (out : p₀ ∉ S)
    (logs : LogInput S) (ind : IndependentClasses B)
    (ep : 0 < ε) (kp : 0 < κ) (eq : ‖τ α‖ = exp (-κ))
    (small : 3*(nEmb K:ℝ)*ε < κ) (β : J → K) :
    ∃ (δ A C : ℝ) (s : Scheme S p₀), 0 < δ ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ u : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (F : MvPolynomial J K) (l : ℝ), F ≠ 0 →
        F.totalDegree ≤ u → 0 ≤ l → l ≤ H/A →
        (∀ i ∈ F.support, IntegralHouse (F.coeff i) l) →
        exp (-(C*limit H (s.m H) δ)) ≤ ‖eval₂Hom τ (xi B τ α β) F‖ := by
  obtain ⟨δ,G,b,C,D,s,dp,_,p,_,_,get⟩ :=
    exactCuts (α := α) w hs hp out logs ind τ (eq.trans_lt (exp_lt_one_iff.mpr (by linarith))) β
  let C₂ := max 0 (log C)+1
  let A := max 1 (4*dim K*(C₂+1)/ε+1)
  have c : 0 ≤ C₂ := by unfold C₂; positivity
  have a : 1 ≤ A := le_max_left _ _
  have ap := zero_le_one.trans a
  refine ⟨δ,A,κ+1+C₂+2,s,dp,a,by positivity,fun u => ?_⟩
  obtain ⟨E,eo,bx⟩ := get A ε C₂ a ep c (by unfold C₂; linarith [le_max_right (0:ℝ) (log C)])
    (by unfold A; exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) u
  obtain ⟨T,ts,v⟩ := valSmall (K := K) s (Fintype.card J) u ap b G
  filter_upwards [bx,uniformFirst w hs s dp ep kp eq small (beforeSmall s (Fintype.card J) ap u),
    eventualLe eo,eventualLe ts,s.limits 1 dp] with H box strong e t lim F l nz deg lp le house
  obtain ⟨inst,P,ct,ev,wi⟩ := box
  have ub : degree A u P.R ≤ before S (Fintype.card J) A u (s.m H) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr P.count) (by positivity))
  have z : Strong P H (degree A u P.R) δ ε κ τ α := strong P _ ub ct ev
  have y := z.witness p ev wi nz deg le house (T := T H)
    (fun V vd vh => v H P.R P.count V _ vd vh τ _ (fun j => (ev.1 j).2))
  apply le_trans _ y
  apply exp_le_exp.mpr
  have n : (H:ℝ) ≤ limit H (s.m H) δ := by exact_mod_cast (limitBounds lim).1
  nlinarith only [e,t,n,lp,mul_le_mul_of_nonneg_left n c]
end I4Base.First
