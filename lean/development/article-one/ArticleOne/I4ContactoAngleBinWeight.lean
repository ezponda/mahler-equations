import ArticleOne.I4ContactoAngleComplementCost
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem verticalPower {ι : Type} (S : Finset ι) (a b l : ι → ℝ)
    {t R x y D β : ℝ} (pt : 0 < t) (pR : 0 < R) (pd : 0 ≤ D) (pβ : 0 < β)
    (bounds : ∀ i ∈ S, t ≤ l i ∧ l i ≤ R)
    (cross : ∀ i ∈ S, a i-l i ≤ x ∧ x ≤ a i)
    (reach : ∀ i ∈ S, b i-l i ≤ y+D ∧ y ≤ b i)
    (dis : (S : Set ι).PairwiseDisjoint fun i => triInterior (a i) (b i) (l i)) :
    ∑ i ∈ S, (l i)^(1+β) ≤ 16*(D+2*R)*R^β/(1-(2:ℝ)^(-β)) := by
  let T := S.image (fun i => legBin R (l i))
  let F := fun j : ℕ => S.filter fun i => legBin R (l i)=j
  have eq : S = T.biUnion F := by
    ext i
    exact ⟨fun hi => mem_biUnion.mpr ⟨_,mem_image_of_mem _ hi,mem_filter.mpr ⟨hi,rfl⟩⟩,
      fun h => by obtain ⟨j,_,hj⟩ := mem_biUnion.mp h; exact (mem_filter.mp hj).1⟩
  have disF : (T : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr fun k a b => h ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  let q := (2:ℝ)^(-β)
  have pq : 0 ≤ q := by unfold q;positivity
  have hq : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have cap (j : ℕ) : mesh R j ≤ R := div_le_self pR.le (one_le_pow₀ (by norm_num))
  have meshPower (j : ℕ) : (mesh R j)^β=R^β*q^j := by
    unfold mesh q
    rw [div_rpow pR.le (by positivity),← rpow_natCast (2:ℝ) j,← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
      div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),← rpow_natCast _ j,← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 2
    ring
  have per (j : ℕ) : ∑ i ∈ F j, (l i)^(1+β) ≤ 16*(D+2*R)*R^β*q^j := by
    let r := mesh R j
    have pr : 0 < r := by unfold r mesh;positivity
    have bnd (i) (hi : i ∈ F j) : r/2 ≤ l i ∧ l i ≤ r := by
      obtain ⟨hi',e⟩ := mem_filter.mp hi
      have u := legBinBounds (pt.trans_le (bounds i hi').1) (bounds i hi').2
      rwa [e] at u
    have h := verticalBin (F j) a b l pr pd bnd
      (fun i hi => cross _ (mem_filter.mp hi).1) (fun i hi => reach _ (mem_filter.mp hi).1)
      (fun _ hi _ hj e => dis (filter_subset _ _ hi) (filter_subset _ _ hj) e)
    have h' : (↑((F j).card):ℝ)*r ≤ 16*(D+2*R) := h.trans (by linarith [cap j])
    calc
      _ ≤ ∑ _i ∈ F j, r*r^β := by
        apply sum_le_sum
        intro i hi
        have li := (pt.trans_le (bounds i (mem_filter.mp hi).1).1)
        rw [rpow_add li,rpow_one]
        exact mul_le_mul (bnd i hi).2 (rpow_le_rpow li.le (bnd i hi).2 pβ.le) (by positivity) pr.le
      _ = ((F j).card:ℝ)*r*r^β := by rw [sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ 16*(D+2*R)*r^β := mul_le_mul_of_nonneg_right h' (by positivity)
      _ = _ := by dsimp [r];rw [meshPower];ring
  rw [eq,sum_biUnion disF]
  refine (sum_le_sum fun j _ => per j).trans ?_
  rw [← mul_sum,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    ((hasSum_geometric_of_lt_one pq hq).summable.sum_le_tsum T (fun j _ => pow_nonneg pq j)
      |>.trans_eq (hasSum_geometric_of_lt_one pq hq).tsum_eq) (by positivity)

theorem verticalRepairWeight {ι : Type} (S : Finset ι) (a b l : ι → ℝ)
    {t R h x y D β : ℝ} (pt : 0 < t) (ph : 0 < h) (hr : h ≤ R)
    (pd : 0 ≤ D) (pβ : 0 < β)
    (bounds : ∀ i ∈ S, t ≤ l i ∧ l i ≤ R)
    (cross : ∀ i ∈ S, a i-l i ≤ x ∧ x ≤ a i)
    (reach : ∀ i ∈ S, b i-l i ≤ y+D ∧ y ≤ b i)
    (dis : (S : Set ι).PairwiseDisjoint fun i => triInterior (a i) (b i) (l i)) :
    ∑ i ∈ S, l i*(min (l i) h)^β ≤
      16*(D+2*R)*h^β*((legBin R h:ℝ)+1+(1-(2:ℝ)^(-β))⁻¹) := by
  let U := S.filter fun i => h ≤ l i
  let V := S.filter fun i => ¬ h ≤ l i
  have pR := ph.trans_le hr
  have u := (verticalTotal U a b l ph pR pd
    (fun i hi => ⟨(mem_filter.mp hi).2,(bounds i (mem_filter.mp hi).1).2⟩)
    (fun i hi => cross _ (mem_filter.mp hi).1) (fun i hi => reach _ (mem_filter.mp hi).1)
    (fun _ hi _ hj e => dis (filter_subset _ _ hi) (filter_subset _ _ hj) e)).2
  have v := verticalPower V a b l pt ph pd pβ
    (fun i hi => ⟨(bounds i (mem_filter.mp hi).1).1,le_of_not_ge (mem_filter.mp hi).2⟩)
    (fun i hi => cross _ (mem_filter.mp hi).1) (fun i hi => reach _ (mem_filter.mp hi).1)
    (fun _ hi _ hj e => dis (filter_subset _ _ hi) (filter_subset _ _ hj) e)
  have eq (i) (hi : i ∈ U) : l i*(min (l i) h)^β = l i*h^β := by
    rw [min_eq_right (mem_filter.mp hi).2]
  have e' (i) (hi : i ∈ V) : l i*(min (l i) h)^β = (l i)^(1+β) := by
    rw [min_eq_left (le_of_not_ge (mem_filter.mp hi).2),
      rpow_add (pt.trans_le (bounds i (mem_filter.mp hi).1).1),rpow_one]
  rw [← sum_filter_add_sum_filter_not (s:=S) (fun i => h ≤ l i)]
  change (∑ i ∈ U, l i*(min (l i) h)^β)+(∑ i ∈ V, l i*(min (l i) h)^β) ≤ _
  rw [sum_congr rfl eq,sum_congr rfl e',← sum_mul]
  have q : (2:ℝ)^(-β) < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have a₀ := mul_le_mul_of_nonneg_right u (rpow_nonneg ph.le β)
  have a₁ := v.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : 16*(D+2*h) ≤ 16*(D+2*R)) (rpow_nonneg ph.le _))
    (sub_nonneg.mpr q.le))
  exact (add_le_add a₀ a₁).trans_eq (by ring)
