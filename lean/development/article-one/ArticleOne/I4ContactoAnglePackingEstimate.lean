import ArticleOne.I4ContactoAnglePackingCost
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

theorem packingEstimate {ι : Type} {x y W t g : ℝ} {K : ℕ} (pK : 0 < K) (pW : 0 < W)
    (px : 0 < x) (xW : x ≤ W) (pt : 0 < t) (tw : t ≤ W)
    (pg : 0 < g) (hg : g < 1) (entropy : (2:ℝ)^(2-g)=3)
    (u : Finset ι) (a b l : ι → ℝ)
    (retained : ∀ i ∈ u, t ≤ l i)
    (bounds : ∀ i ∈ u, x ≤ a i ∧ a i ≤ x+W ∧ y ≤ b i ∧ b i ≤ y+K*W ∧ 0 ≤ a i-l i)
    (dis : (u : Set ι).PairwiseDisjoint fun i => triXY (a i) (b i) (l i)) :
    let β := 1-g
    let D := (K:ℝ)*W
    let R := 2*W
    let q := (1-(2:ℝ)^(-β))⁻¹
    let A := (area (complement x y W D u a b l)).toReal
    (K:ℝ)^β*W^(2-g) ≤
      A*t^(-g) + 384*t^β*q*(4*A/t+W+D+16*(D+9*W)*(legBin R t+2)) +
      thinConstant g*(16*(D+4*W)*x^β*(legBin R x+1+q)+80*W*R^β*q) := by
  let D := (K:ℝ)*W
  let R := 2*W
  let β := 1-g
  let q := (1-(2:ℝ)^(-β))⁻¹
  let A := (area (complement x y W D u a b l)).toReal
  let s := u.filter fun i => x ≤ a i-l i ∧ y ≤ b i-l i
  let X := u.filter fun i => a i-l i < x
  let Y := u.filter fun i => b i-l i < y
  have pR : 0 < R := by unfold R;positivity
  have pD : 0 ≤ D := by unfold D;positivity
  have lcap (i) (hi : i ∈ u) : l i ≤ R := by dsimp [R];linarith [(bounds i hi).2.1,(bounds i hi).2.2.2.2]
  have sub (j) : j ∈ u \ s → j ∈ X ∪ Y := by
    intro h
    obtain ⟨hu,hs⟩ := Finset.mem_sdiff.mp h
    have e : ¬ (x ≤ a j-l j ∧ y ≤ b j-l j) := fun z => hs (mem_filter.mpr ⟨hu,z⟩)
    push Not at e
    by_cases h : a j-l j < x
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hu,e (le_of_not_gt h)⟩)
  have dx : (X : Set ι).PairwiseDisjoint fun i => triInterior (a i) (b i) (l i) := by
    intro i hi j hj ne
    refine (dis (filter_subset _ _ hi) (filter_subset _ _ hj) ne).mono ?_ ?_ <;>
      exact fun _ h => ⟨h.1.le,h.2.1.le,h.2.2.le⟩
  have dy : (Y : Set ι).PairwiseDisjoint fun i => triInterior (b i) (a i) (l i) := by
    intro i hi j hj ne
    apply Set.disjoint_left.mpr
    intro z h k
    have a₀ : z.swap ∈ triXY (a i) (b i) (l i) := ⟨h.2.1.le,h.1.le,by dsimp;linarith [h.2.2]⟩
    have b₀ : z.swap ∈ triXY (a j) (b j) (l j) := ⟨k.2.1.le,k.1.le,by dsimp;linarith [k.2.2]⟩
    exact Set.disjoint_left.mp (dis (filter_subset _ _ hi) (filter_subset _ _ hj) ne) a₀ b₀
  have xb (i) (hi : i ∈ X) := bounds i (filter_subset _ _ hi)
  have yb (i) (hi : i ∈ Y) := bounds i (filter_subset _ _ hi)
  have xc (i) (hi : i ∈ X) : a i-l i ≤ x ∧ x ≤ a i := ⟨(mem_filter.mp hi).2.le,(xb i hi).1⟩
  have yc (i) (hi : i ∈ Y) : b i-l i ≤ y ∧ y ≤ b i := ⟨(mem_filter.mp hi).2.le,(yb i hi).2.2.1⟩
  have xr (i) (hi : i ∈ X) : b i-l i ≤ y+D ∧ y ≤ b i :=
    ⟨by linarith [(xb i hi).2.2.2.1,retained i (filter_subset _ _ hi)],(xb i hi).2.2.1⟩
  have yr (i) (hi : i ∈ Y) : a i-l i ≤ x+W ∧ x ≤ a i :=
    ⟨by linarith [(yb i hi).2.1,retained i (filter_subset _ _ hi)],(yb i hi).1⟩
  have xl (i) (hi : i ∈ X) : t ≤ l i ∧ l i ≤ R :=
    ⟨retained i (filter_subset _ _ hi),lcap i (filter_subset _ _ hi)⟩
  have yl (i) (hi : i ∈ Y) : t ≤ l i ∧ l i ≤ R :=
    ⟨retained i (filter_subset _ _ hi),lcap i (filter_subset _ _ hi)⟩
  obtain ⟨xcard,xlegs⟩ := verticalTotal X a b l pt pR pD xl xc xr dx
  obtain ⟨ycard,ylegs⟩ := verticalTotal Y b a l pt pR pW.le yl yc yr dy
  let C := 32*(D+9*W)
  let L := 16*(D+9*W)*(legBin R t+1)
  have c : ((u \ s).card:ℝ)*t ≤ C := by
    have cards := (Finset.card_le_card sub).trans (card_union_le X Y)
    have h := mul_le_mul_of_nonneg_right (by exact_mod_cast cards : ((u \ s).card:ℝ) ≤ X.card+Y.card) pt.le
    unfold C R at *
    nlinarith only [h,xcard,ycard]
  have sumLegs : ∑ i ∈ u \ s,l i ≤ L := by
    have n (i) (hi : i ∈ X ∪ Y) : 0 ≤ l i := by
      have h := (mem_union.mp hi).elim (fun k => xl i k) (fun k => yl i k)
      exact pt.le.trans h.1
    have d : 0 ≤ ∑ i ∈ X ∩ Y, l i :=
      sum_nonneg fun i hi => n i (mem_union_left _ (mem_inter.mp hi).1)
    have h := sum_union_inter (f:=l) (s₁:=X) (s₂:=Y)
    refine (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => n i hi)).trans
      ((show ∑ i ∈ X ∪ Y,l i ≤ (∑ i ∈ X,l i)+(∑ i ∈ Y,l i) by linarith only [h,d]).trans ?_)
    unfold L
    change (∑ i ∈ X,l i)+(∑ i ∈ Y,l i) ≤ 16*(D+9*W)*(legBin R t+1)
    have e : 16*(D+2*R)*(legBin R t+1)+16*(W+2*R)*(legBin R t+1) =
        16*(D+9*W)*(legBin R t+1) := by unfold R; ring
    exact (add_le_add xlegs ylegs).trans_eq e
  have k := packingCost pK pW pt tw pg hg entropy s u (filter_subset _ _) a b l retained
    (fun i hi => ⟨(bounds i hi).1,(bounds i hi).2.1,(bounds i hi).2.2.1,(bounds i hi).2.2.2.1⟩)
    dis (fun i hi => by
      obtain ⟨hu,hh⟩ := mem_filter.mp hi
      exact ⟨hh.1,(bounds i hu).2.1,hh.2,(bounds i hu).2.2.2.1⟩) c sumLegs
  have pβ : 0 < β := sub_pos.mpr hg
  have repairX := verticalRepairWeight X a b l pt px (by unfold R;linarith) pD pβ xl xc xr dx
  have repairY := verticalPower Y b a l pt pR pW.le pβ yl yc yr dy
  let T := thinConstant g
  have pT : 0 < T := thinConstantPos hg
  have cut : ∑ i ∈ u, cutCharge g (a i) (b i) (l i) x y ≤
      T*(16*(D+4*W)*x^β*(legBin R x+1+q)+80*W*R^β*q) := by
    unfold cutCharge
    rw [sum_add_distrib]
    have leftEq : (∑ i ∈ u, T*l i*(max x (a i-l i)-(a i-l i))^β) =
        ∑ i ∈ X, T*l i*(max x (a i-l i)-(a i-l i))^β := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hn
      have n : x ≤ a i-l i := le_of_not_gt (fun z => hn (mem_filter.mpr ⟨hi,z⟩))
      rw [max_eq_right n,sub_self,zero_rpow pβ.ne',mul_zero]
    have left : ∑ i ∈ X, T*l i*(max x (a i-l i)-(a i-l i))^β ≤
        T*(16*(D+4*W)*x^β*(legBin R x+1+q)) := by
      have e : 16*(D+2*R)=16*(D+4*W) := by unfold R;ring
      rw [e] at repairX
      refine (sum_le_sum (g:=fun i => T*(l i*(min (l i) x)^β)) fun i hi => ?_).trans
        (by rw [← mul_sum];exact mul_le_mul_of_nonneg_left repairX pT.le)
      have ll := leftBoxSize (pt.le.trans (xl i hi).1) (xb i hi).1
        (by linarith [(xb i hi).2.2.2.2] : x-(a i-l i) ≤ (1:ℝ)*x) (by positivity)
      rw [one_mul] at ll
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rpow_le_rpow ll.1 ll.2.1 pβ.le)
        (pt.le.trans (xl i hi).1)) pT.le
    have right : (∑ i ∈ u, if y ≤ b i-l i then 0 else T*l i*(l i)^β) ≤ T*(80*W*R^β*q) := by
      have ee : ∑ i ∈ u, (if y ≤ b i-l i then 0 else T*l i*(l i)^β) =
          ∑ i ∈ u, (if ¬ y ≤ b i-l i then T*l i*(l i)^β else 0) :=
        sum_congr rfl fun i _ => (ite_not _ _ _).symm
      rw [ee,← sum_filter]
      have yy : (u.filter fun i => ¬ y ≤ b i-l i) = Y := by ext i; simp [Y,not_le]
      rw [yy]
      change (∑ i ∈ Y, T*l i*(l i)^β) ≤ _
      have e (i) (hi : i ∈ Y) : T*l i*(l i)^β = T*(l i)^(1+β) := by
        rw [mul_assoc,rpow_add (pt.trans_le (yl i hi).1),rpow_one]
      rw [sum_congr rfl e,← mul_sum]
      apply mul_le_mul_of_nonneg_left _ pT.le
      exact repairY.trans_eq (by unfold R q;ring)
    have c := add_le_add left right
    change (∑ i ∈ u, T*l i*(max x (a i-l i)-(a i-l i))^β) +
      (∑ i ∈ u, if y ≤ b i-l i then 0 else T*l i*(l i)^β) ≤ _
    rw [leftEq]
    exact c.trans_eq (by ring)
  dsimp only
  refine k.trans ((add_le_add le_rfl cut).trans_eq ?_)
  dsimp [C,L,q,R,β,T,D]
  ring
