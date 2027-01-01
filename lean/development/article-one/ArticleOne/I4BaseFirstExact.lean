import ArticleOne.I4BaseFirstCuts
import ArticleOne.I4DispersaExactCuts
noncomputable section
namespace I4Base.First
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter MvPolynomial
open I4Dispersa.Boxes
open scoped Classical
variable {K J : Type} [Field K] [NumberField K] [Fintype J] {S : Alphabet}
    {B : J → MvPowerSeries S K} {d H m q D v : ℕ} [NeZero m]
    {δ ε κ Y : ℝ} {τ : K →+* ℂ} {α : K} {P : SectionBasis B m d}

theorem evalIdentity (P : SectionBasis B m d) (τ : K →+* ℂ) (α : K)
    (x : Idx P.R q H m → ℤ) (D : ℕ) :
    eval₂Hom τ (value (cols P) (lowerCut H m) τ α) (evalP P.res D α x) =
      (D:ℂ)^H * evaluation P H τ α (time P.res) expo x := by
  rw [evalP_eq,map_mul,eval₂Hom_C,map_pow,map_natCast,map_sum,evaluation,plug]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [eval₂Hom_monomial,map_mul,map_pow,map_intCast,Finsupp.prod]
  ring

theorem Strong.exactBound (h : Strong P H q δ ε κ τ α) (dp : 0 < D)
    {W : MvPolynomial (Fin P.R) K} (ex : Boxes.Exact P.res H q v D α (ε*m) Y W) :
    let g := value (cols P) (lowerCut H m) τ α
    ∃ V : MvPolynomial (Fin P.R) K, V.totalDegree ≤ q-v ∧ PolyHouse V Y ∧
      eval₂Hom τ g V ≠ 0 ∧ exp (-((κ+1)*limit H m δ)) ≤
        ‖eval₂Hom τ g W‖*‖eval₂Hom τ g V‖ := by
  obtain ⟨x,V,f,deg,house,e⟩ := Boxes.toBox P ex
  rw [← evalP_eq] at e
  let g := value (cols P) (lowerCut H m) τ α
  have a := congrArg (eval₂Hom τ g) e
  unfold g at a
  rw [evalIdentity,map_mul] at a
  have b := h _ _ _ f
  have dn : (D:ℂ)^H ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr dp.ne')
  have zn := h.nonzero f
  refine ⟨V,deg,house,?_,?_⟩
  · intro no
    apply mul_ne_zero dn zn
    exact a.trans (mul_eq_zero_of_right _ no)
  · rw [← norm_mul,← a,norm_mul,norm_pow,Complex.norm_natCast]
    exact b.trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by exact_mod_cast dp)))
end I4Base.First
