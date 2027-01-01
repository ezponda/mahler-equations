import ArticleOne.I4BaseFirstExact
import ArticleOne.I4DispersaValueV
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter MvPolynomial
open I4Dispersa.Boxes
open scoped Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {d H m u D : ℕ} [NeZero m]
    {δ ε κ G A E b C₂ : ℝ} {τ : K →+* ℂ} {α : K} {β : J → K} {P : SectionBasis B m d}

theorem evalW (ev : Evaluated P (lowerCut H m) τ α β G) (q u : ℕ) (F : MvPolynomial J K) :
    eval₂Hom τ (value (cols P) (lowerCut H m) τ α)
      (transformed q u (shift B (lowerCut H m) α β) P.J F) =
        (q:ℂ)^u * eval₂Hom τ (xi B τ α β) F := by
  let g := value (cols P) (lowerCut H m) τ α
  let a := affineVars (shift B (lowerCut H m) α β) P.J
  have t : (eval₂Hom τ g).comp (aeval a).toRingHom = eval₂Hom τ (xi B τ α β) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i
      simp [a,affineVars,linearForm,g,ev.2 i]
  rw [transformed,map_mul,eval₂Hom_C,map_pow,map_natCast]
  exact congrArg ((q:ℂ)^u * ·) (DFunLike.congr_fun t F)

theorem Strong.witness (h : Strong P H (degree A u P.R) δ ε κ τ α) (dp : 0 < D)
    (ev : Evaluated P (lowerCut H m) τ α β G)
    (w : Witness P H D u α β A ε C₂ E b)
    {F : MvPolynomial J K} {l T : ℝ} (nz : F ≠ 0) (deg : F.totalDegree ≤ u)
    (le : l ≤ H/A) (house : ∀ i ∈ F.support, IntegralHouse (F.coeff i) l)
    (vv : ∀ V : MvPolynomial (Fin P.R) K, V.totalDegree ≤ degree A u P.R →
      PolyHouse V (C₂*H-l+b) →
      ‖eval₂Hom τ (value (cols P) (lowerCut H m) τ α) V‖ ≤ exp (C₂*H-l+T)) :
    exp (-((κ+1)*limit H m δ + E + (C₂*H-l+T))) ≤ ‖eval₂Hom τ (xi B τ α β) F‖ := by
  obtain ⟨q,_,qle,t⟩ := w
  obtain ⟨V,vd,vh,_,r⟩ := h.exactBound dp (t F l nz deg le house)
  rw [evalW ev,norm_mul,norm_pow,Complex.norm_natCast] at r
  rw [Nat.cast_pow] at qle
  have v := vv V (vd.trans (Nat.sub_le _ _)) vh
  have a := r.trans (mul_le_mul (mul_le_mul_of_nonneg_right qle (norm_nonneg _))
    v (norm_nonneg _) (by positivity))
  rw [show -((κ+1)*limit H m δ+E+(C₂*H-l+T)) =
    -((κ+1)*limit H m δ)-E-(C₂*H-l+T) by ring,exp_sub,exp_sub,
    div_le_iff₀ (exp_pos _),div_le_iff₀ (exp_pos _)]
  exact a.trans_eq (by ring)
end I4Base.First
