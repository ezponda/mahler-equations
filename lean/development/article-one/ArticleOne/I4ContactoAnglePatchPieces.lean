import ArticleOne.I4ContactoAnglePatch
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def thinConstant (g : ℝ) := 1+768/(1-(2:ℝ)^(-(1-g)))

lemma thinConstantPos {g : ℝ} (hg : g < 1) : 0 < thinConstant g := by
  unfold thinConstant
  have p := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ)<2) (show -(1-g) < 0 by linarith)
  positivity

theorem closedRectanglePatch {x y W D g : ℝ} (pW : 0 ≤ W) (pD : 0 ≤ D) (hg : g < 1) :
    Patch g (rectWV x y W D) (thinConstant g*(W+D)*(min W D)^(1-g)) := by
  by_cases z : min W D = 0
  · have e : W=0 ∨ D=0 := by
      rcases le_total W D with h|h
      · exact Or.inl (by simpa only [min_eq_left h] using z)
      exact Or.inr (by simpa only [min_eq_right h] using z)
    have h : area (rectWV x y W D)=0 := by
      rw [rectCoordinate,areaCoordinates,rect _ _ _ _ pW]
      rcases e with h|h <;> simp [h]
    simpa [z,zero_rpow (show 1-g ≠ 0 by linarith)] using (emptyPatch (g:=g) h)
  have p : 0 < min W D := lt_of_le_of_ne (le_min pW pD) (Ne.symm z)
  have sm : W = min W D ∨ D = min W D := by
    rcases le_total W D with h|h
    · exact Or.inl (min_eq_left h).symm
    exact Or.inr (min_eq_right h).symm
  obtain ⟨I,ic,T,ds,sum,h⟩ := thinRectangle (x:=x) (y:=y) (lt_of_lt_of_le p (min_le_left _ _))
    (lt_of_lt_of_le p (min_le_right _ _)) p (min_le_left _ _) (min_le_right _ _) sm hg
  exact ⟨I,I,ic,ic,T,T,ds.pl,ds.nl,ds.pSub,ds.nSub,ds.positiveDisjoint,ds.negativeDisjoint,ds.cross,
    ds.cover,sum,sum,h⟩

theorem trianglePatch {a b l g : ℝ} (p : 0 ≤ l) : Patch g (wx ⁻¹' triXY a b l) 0 := by
  have cov := wxQMP.ae (closedTriAE a b l)
  by_cases h : l=0
  · have e : triInterior a b l = ∅ := by
      ext z
      change z.1 < a ∧ z.2 < b ∧ a+b-l < z.1+z.2 ↔ False
      rw [h,sub_zero]
      exact ⟨fun u => by linarith [u.1,u.2.1,u.2.2],False.elim⟩
    change (wx ⁻¹' triXY a b l : Set (ℝ × ℝ)) ≤ᵐ[area] wx ⁻¹' triInterior a b l at cov
    rw [e,Set.preimage_empty,ae_le_set,sdiff_empty] at cov
    exact emptyPatch cov
  have pos : 0 < l := lt_of_le_of_ne p (Ne.symm h)
  let T := fromXY a b l
  refine ⟨Unit,Empty,inferInstance,inferInstance,fun _ => T,Empty.elim,
    fun _ => pos,by intro i;exact i.elim,?_,by intro i;exact i.elim,?_,
    by intro i;exact i.elim,by intro i j;exact j.elim,?_,
    (hasSum_fintype _).summable,by simp,by simp⟩
  · intro _ z hz
    have e : z ∈ wx ⁻¹' triInterior a b l := by rwa [trianglePreimage]
    exact ⟨e.1.le,e.2.1.le,e.2.2.le⟩
  · intro i j ne
    exact (ne (Subsingleton.elim _ _)).elim
  · filter_upwards [cov] with z u hz
    exact Or.inl (Set.mem_iUnion.mpr ⟨(),(trianglePreimage a b l) ▸ u hz⟩)

lemma patchRectXY {x y a b g : ℝ} (px : x ≤ a) (py : y ≤ b) (hg : g < 1) :
    Patch g (wx ⁻¹' (Icc x a ×ˢ Icc y b))
      (thinConstant g*((a-x)+(b-y))*(min (a-x) (b-y))^(1-g)) := by
  have h := closedRectanglePatch (x:=x) (y:=y) (sub_nonneg.mpr px) (sub_nonneg.mpr py) hg
  rwa [rectCoordinate,add_sub_cancel,add_sub_cancel] at h
