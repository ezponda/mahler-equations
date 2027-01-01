import ArticleOne.I4BaseExclude
import ArticleOne.I4DispersaDegree
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open NumberField Real MvPolynomial
open scoped NumberField Classical
variable {K α ι κ : Type} [Field K] [NumberField K] [Fintype κ]
    {x y : K} {L T : ℝ}

theorem IntegralHouse.zero (L : ℝ) : IntegralHouse (0:K) L :=
  ⟨0,by simp,fun τ => by simpa using (exp_pos L).le⟩

theorem IntegralHouse.mono (h : IntegralHouse x L) (le : L ≤ T) : IntegralHouse x T := by
  obtain ⟨z,e,hz⟩ := h
  exact ⟨z,e,fun τ => (hz τ).trans (exp_le_exp.mpr le)⟩

theorem IntegralHouse.mul (h : IntegralHouse x L) (g : IntegralHouse y T) :
    IntegralHouse (x*y) (L+T) := by
  obtain ⟨z,rfl,hz⟩ := h
  obtain ⟨w,rfl,hw⟩ := g
  refine ⟨z*w,rfl,fun τ => ?_⟩
  change ‖τ ((z:K)*(w:K))‖ ≤ _
  rw [map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul (hz τ) (hw τ) (norm_nonneg _) (exp_pos _).le

theorem IntegralHouse.nat (q : ℕ) (h : (q:ℝ) ≤ exp L) : IntegralHouse (q:K) L :=
  ⟨q,by simp,fun τ => by simpa using h⟩

theorem IntegralHouse.sum (s : Finset α) (f : α → K) (h : ∀ i ∈ s, IntegralHouse (f i) L)
    (card : (s.card:ℝ) ≤ exp T) : IntegralHouse (∑ i ∈ s, f i) (L+T) := by
  unfold IntegralHouse at h
  choose! z e b using h
  refine ⟨∑ i ∈ s, z i,?_,fun τ => ?_⟩
  · change algebraMap (𝓞 K) K _ = _
    rw [map_sum]
    exact sum_congr rfl e
  · change ‖τ (algebraMap (𝓞 K) K _)‖ ≤ _
    rw [map_sum,map_sum,Real.exp_add,mul_comm]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i hi => b i hi τ)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right card (exp_pos _).le

def PolyHouse (P : MvPolynomial κ K) (L : ℝ) := ∀ t, IntegralHouse (P.coeff t) L

theorem PolyHouse.const (h : IntegralHouse x L) : PolyHouse (C x : MvPolynomial κ K) L := by
  intro t
  rw [coeff_C]
  split
  · exact h
  · exact IntegralHouse.zero _

theorem affineMul (a : K) (v : κ → K) (P : MvPolynomial κ K)
    (ha : IntegralHouse a L) (hv : ∀ j, IntegralHouse (v j) L) (hp : PolyHouse P T) :
    PolyHouse ((C a + linearForm v)*P) (L+T+log (Fintype.card κ+1)) := by
  let f : Option κ → MvPolynomial κ K
    | none => C a * P
    | some j => C (v j) * (X j * P)
  have e : (C a + linearForm v)*P = ∑ j, f j := by
    rw [Fintype.sum_option,add_mul,linearForm,sum_mul]
    simp [f,mul_assoc]
  intro t
  rw [e,coeff_sum]
  apply IntegralHouse.sum
  · rintro (_|j) _
    · change IntegralHouse ((C a * P).coeff t) _
      rw [coeff_C_mul]
      exact ha.mul (hp t)
    · change IntegralHouse ((C (v j) * (X j * P)).coeff t) _
      rw [coeff_C_mul,coeff_X_mul']
      apply (hv j).mul
      split
      · exact hp _
      · exact IntegralHouse.zero _
  · rw [Real.exp_log (by positivity)]
    simp
end I4Dispersa
