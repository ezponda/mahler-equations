import ArticleOne.I4ContactoAnglePatchPieces
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def upperHalf (b : ℝ) : Set (ℝ × ℝ) := {z | b ≤ (wx z).2}
def lowerHalf (b : ℝ) : Set (ℝ × ℝ) := {z | (wx z).2 ≤ b}
def leftHalf (a : ℝ) : Set (ℝ × ℝ) := {z | (wx z).1 ≤ a}
def rightHalf (a : ℝ) : Set (ℝ × ℝ) := {z | a ≤ (wx z).1}

lemma disY (b : ℝ) {F G : Set (ℝ × ℝ)} (hf : F ⊆ lowerHalf b) (hg : G ⊆ upperHalf b) :
    Disjoint (_root_.interior F) (_root_.interior G) := by
  apply Set.disjoint_left.mpr
  intro z a d
  have high : b ≤ (wx z).2 := hg (interior_subset d)
  obtain ⟨ε,p,ball⟩ := Metric.isOpen_iff.mp isOpen_interior z a
  let w := (z.1+ε/2,z.2)
  have wball : w ∈ Metric.ball z ε := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq]
    change max |z.1+ε/2-z.1| (dist z.2 z.2) < ε
    rw [dist_self,max_lt_iff,show z.1+ε/2-z.1=ε/2 by ring,abs_of_pos (by linarith)]
    exact ⟨by linarith,p⟩
  have h := hf (interior_subset (ball wball))
  change (wx w).2 ≤ b at h
  rw [wxApply] at h high
  dsimp [w] at h high
  linarith

lemma disX (a : ℝ) {F G : Set (ℝ × ℝ)} (hf : F ⊆ leftHalf a) (hg : G ⊆ rightHalf a) :
    Disjoint (_root_.interior F) (_root_.interior G) := by
  apply Set.disjoint_left.mpr
  intro z b d
  have high : a ≤ (wx z).1 := hg (interior_subset d)
  obtain ⟨ε,p,ball⟩ := Metric.isOpen_iff.mp isOpen_interior z b
  let w := (z.1+ε/2,z.2)
  have wball : w ∈ Metric.ball z ε := by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq]
    change max |z.1+ε/2-z.1| (dist z.2 z.2) < ε
    rw [dist_self,max_lt_iff,show z.1+ε/2-z.1=ε/2 by ring,abs_of_pos (by linarith)]
    exact ⟨by linarith,p⟩
  have h := hf (interior_subset (ball wball))
  change (wx w).1 ≤ a at h
  rw [wxApply] at h high
  dsimp [w] at h high
  linarith

theorem bottomPatch {a b l y g : ℝ} (p : 0 ≤ l) (q : y ≤ b) (hg : g < 1) :
    Patch g (wx ⁻¹' (triXY a b l ∩ {z | y ≤ z.2})) (thinConstant g*l*l^(1-g)) := by
  let B := max y (b-l)
  let w := B-(b-l)
  let v := b-B
  have pb : B ≤ b := max_le q (by linarith)
  have pl : b-l ≤ B := le_max_right _ _
  have pw : 0 ≤ w := sub_nonneg.mpr pl
  have pv : 0 ≤ v := sub_nonneg.mpr pb
  have eq : w+v=l := by unfold w v;ring
  have e := bottomCut (a:=a) p q
  rw [e,preimage_union]
  have u := trianglePatch (a:=a-w) (b:=b) (l:=v) (g:=g) pv
  have d := patchRectXY (x:=a-w) (y:=B) (a:=a) (b:=b) (by linarith) pb hg
  rw [show a-(a-w)=w by ring,show b-B=v by rfl] at d
  refine patchCostMono (patchUnion u d (disX (a-w) (fun z hz => hz.1) (fun z hz => hz.1.1))) ?_
  rw [zero_add,eq]
  have wle : w ≤ l := by linarith
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow (le_min pw pv) ((min_le_left _ _).trans wle) (by linarith))
    (mul_nonneg (thinConstantPos hg).le p)

theorem bothCutsPatch {a b l x y g : ℝ} (p : 0 ≤ l) (qx : x ≤ a) (qy : y ≤ b) (hg : g < 1) :
    let h := max x (a-l)-(a-l)
    Patch g (wx ⁻¹' (triXY a b l ∩ {z | x ≤ z.1} ∩ {z | y ≤ z.2}))
      (thinConstant g*l*h^(1-g) +
        if y ≤ b-l then 0 else thinConstant g*l*l^(1-g)) := by
  dsimp only
  let X := max x (a-l)
  let h := X-(a-l)
  let v := a-X
  let B := b-h
  have pX : X ≤ a := max_le qx (by linarith)
  have ph : 0 ≤ h := sub_nonneg.mpr (le_max_right _ _)
  have pv : 0 ≤ v := sub_nonneg.mpr pX
  have hv : h+v=l := by unfold h v;ring
  have eq : (leftBox a b l x ∩ {z | y ≤ z.2}) = Icc X a ×ˢ Icc (max y B) b := by
    ext z
    change ((X ≤ z.1 ∧ z.1 ≤ a) ∧ (B ≤ z.2 ∧ z.2 ≤ b)) ∧ y ≤ z.2 ↔
      (X ≤ z.1 ∧ z.1 ≤ a) ∧ (max y B ≤ z.2 ∧ z.2 ≤ b)
    simp only [max_le_iff]
    tauto
  rw [leftCut p qx,Set.union_inter_distrib_right,eq,preimage_union]
  have d := patchRectXY pX (max_le qy (show B ≤ b by have e : B=b-h := rfl;linarith)) hg
  have w : b-max y B ≤ h := by linarith [le_max_right y B,show B=b-h from rfl]
  have d' : Patch g (wx ⁻¹' (Icc X a ×ˢ Icc (max y B) b)) (thinConstant g*l*h^(1-g)) := by
    refine patchCostMono d ?_
    have e : (a-X)+(b-max y B) ≤ l := by dsimp [v] at hv;linarith
    have q := (min_le_right (a-X) (b-max y B)).trans w
    have k := thinConstantPos hg
    exact mul_le_mul (mul_le_mul_of_nonneg_left e k.le)
      (rpow_le_rpow (le_min pv (sub_nonneg.mpr (max_le qy (show B ≤ b by have e : B=b-h := rfl;linarith)))) q
        (by linarith)) (rpow_nonneg (le_min pv (sub_nonneg.mpr (max_le qy (show B ≤ b by have e : B=b-h := rfl;linarith)))) _) (mul_nonneg k.le p)
  have u : Patch g (wx ⁻¹' (triXY a B v ∩ {z | y ≤ z.2}))
      (if y ≤ b-l then 0 else thinConstant g*l*l^(1-g)) := by
    by_cases small : y ≤ b-l
    · rw [ite_eq_left small]
      have e : triXY a B v ∩ {z | y ≤ z.2} = triXY a B v := by
        apply Set.inter_eq_left.mpr
        intro z hz
        have h₀ := (triangleBox hz).2.1
        change y ≤ z.2
        dsimp [B] at h₀
        linarith
      rw [e]
      exact trianglePatch pv
    rw [ite_eq_right small]
    by_cases h : y ≤ B
    · apply patchCostMono (bottomPatch pv h hg)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : v ≤ l) (thinConstantPos hg).le)
        (rpow_le_rpow pv (by linarith) (by linarith)) (by positivity) (by have h := thinConstantPos hg; positivity)
    have e : triXY a B v ∩ {z | y ≤ z.2} = ∅ := by
      ext z
      change ((z.1 ≤ a ∧ z.2 ≤ B ∧ a+B-v ≤ z.1+z.2) ∧ y ≤ z.2) ↔ False
      exact ⟨fun z => h (z.2.trans z.1.2.1),False.elim⟩
    rw [e,Set.preimage_empty]
    exact patchCostMono (emptyPatch (by simp)) (by have h := thinConstantPos hg; positivity)
  rw [add_comm]
  exact patchUnion u d' (disY B (fun z hz => hz.1.2.1)
    (fun z hz => (le_max_right y B).trans hz.2.1))
