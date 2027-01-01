import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaW
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real I4Base.Reduction ArticleI Filter MvPolynomial Asymptotics
open scoped NumberField Classical
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {S : Alphabet}
    {B : ι → MvPowerSeries S F} {p₀ : ℕ}

theorem tinyLittle (s : Scheme S p₀) {f : ℕ → ℝ} (t : Tiny s.m f) (p : ∀ H, 0 ≤ f H) :
    f =o[atTop] (fun H => (H : ℝ)) := by
  apply IsBigO.trans_isLittleO _ (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply IsBigO.of_bound 1
  filter_upwards [t (1/4) (by norm_num),s.below (a:=1/4) (by norm_num)] with H a b
  change ‖f H‖ ≤ 1*‖log (H:ℝ)‖
  rw [Real.norm_eq_abs,abs_of_nonneg (p H),one_mul,Real.norm_eq_abs]
  exact le_trans (by linarith [p H]) (le_abs_self _)

theorem uniformW (w : Model B) (s : Scheme S p₀) (u : ℕ)
    (T : ℕ → ℝ) (t : T =o[atTop] (fun H => (H:ℝ))) :
    ∃ E : ℕ → ℝ, E =o[atTop] (fun H => (H:ℝ)) ∧
      ∀ H, ∀ P : SectionBasis B (s.m H) w.d, ∀ τ : ι → F, DenHouse τ (T H) →
      ∃ q : ℕ, 0 < q ∧ ((q^u:ℕ):ℝ) ≤ exp (E H) ∧
      ∀ (A : MvPolynomial ι F) (h : ℝ), A ≠ 0 → A.totalDegree ≤ u →
      (∀ a ∈ A.support, IntegralHouse (A.coeff a) h) →
      let W := transformed q u τ P.J A
      W.totalDegree = A.totalDegree ∧ W ≠ 0 ∧ PolyHouse W (h+E H) ∧
        ∃ V : MvPolynomial (Fin P.R) (𝓞 F), MvPolynomial.map (algebraMap (𝓞 F) F) V = W := by
  obtain ⟨L,tl,pl,j⟩ := uniformJ w s
  let r (H : ℕ) := (cost S (s.m H) (Fintype.card ι) : ℝ)
  let c := (Fintype.card ι:ℝ)*log (u+1)
  let E (H : ℕ) := u*(T H+L H+r H)+c
  have grow : Tendsto s.m atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [s.grow.eventually (eventually_ge_atTop (N:ℝ))] with H e
    exact_mod_cast e
  have pc : 0 ≤ c := mul_nonneg (by positivity) (Real.log_nonneg (by simp))
  have pr (H) : 0 ≤ r H := Nat.cast_nonneg _
  have eo : E =o[atTop] (fun H => (H:ℝ)) :=
    (((t.add (tinyLittle s tl pl)).add (tinyLittle s (s.costSmall _) pr)).const_mul_left
      (u:ℝ)).add (tinyLittle s (tinyConst grow c) (fun _ => pc))
  refine ⟨E,eo,?_⟩
  intro H P τ ht
  obtain ⟨hj⟩ := j H P
  refine ⟨ht.q*hj.q,Nat.mul_pos ht.pos hj.pos,?_,?_⟩
  · rw [Nat.cast_pow]
    apply le_trans _ (exp_le_exp.mpr (show (u:ℝ)*(T H+L H) ≤ E H by
      unfold E
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) u) (pr H)]))
    rw [Real.exp_nat_mul,Real.exp_add,Nat.cast_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul ht.bound hj.bound (by positivity) (exp_pos _).le) _
  intro A h nz hu ha
  obtain ⟨de,ne⟩ := transformedDegree _ u (Nat.mul_pos ht.pos hj.pos) τ P.J P.full A nz
  have b := transformedHouse ht hj u A hu ha
  refine ⟨de,ne,fun z => (b z).mono ?_,b.lift⟩
  have hr : (P.R : ℝ) ≤ r H := Nat.cast_le.mpr
    (P.count.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _)))
  have l : log (P.R+1) ≤ r H := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < P.R+1 by positivity)]
  rw [Fintype.card_fin]
  unfold E c
  nlinarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) u)]
end I4Dispersa
