import ArticleOne.I4ContactoAngleDyadicCount
open MeasureTheory Real Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

lemma gridArea {t : ℝ} (pt : 0 < t) (u : GridSquare) :
    area (gridOpen t u) = ENNReal.ofReal ((mesh t u.level)^2) := by
  have p : 0 ≤ mesh t u.level := by unfold mesh;positivity
  rw [gridOpen,axisOpen,axisOpen,area,Measure.prod_prod,volume_Ioo,volume_Ioo,
    show ((u.col:ℝ)+1)*mesh t u.level-u.col*mesh t u.level=mesh t u.level by ring,
    show ((u.row:ℝ)+1)*mesh t u.level-u.row*mesh t u.level=mesh t u.level by ring,
    pow_two,ENNReal.ofReal_mul p]

lemma measurableGrid (t : ℝ) (u : GridSquare) : MeasurableSet (gridOpen t u) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem dyadicCost {t g : ℝ} (pt : 0 < t) (hg : g < 1)
    {F : Set (ℝ × ℝ)} (op : IsOpen F) (finite : area F ≠ ∞)
    {ι : Type} (S : Finset ι) (E : ι → Edge)
    (border : frontier F ⊆ ⋃ i ∈ S, (E i).point '' Icc (0:ℝ) 1) :
    let term := fun u : {u // selected t F u} => (mesh t u.val.level)^(2-g)
    Summable term ∧
    (∑' u, term u) ≤ (area F).toReal*t^(-g) +
      (64*t^(1-g)*((∑ i ∈ S, (E i).length)+t*S.card))/(1-(2:ℝ)^(-(1-g))) := by
  let T := {u // selected t F u}
  let l := fun u : T => u.val.level
  let f := fun u : T => (mesh t u.val.level)^(2-g)
  let L := ∑ i ∈ S, (E i).length
  let A := (area F).toReal*t^(-g)
  let B := 64*t^(1-g)*(L+t*S.card)
  let q := (2:ℝ)^(-(1-g))
  have pB : 0 ≤ B := by unfold B; have pL : 0 ≤ L := Finset.sum_nonneg fun i _ => (E i).nonneg; positivity
  have pq : 0 < q := by unfold q;positivity
  have ql : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have fpos (u) : 0 ≤ f u := by unfold f mesh;positivity
  have fiber (n : ℕ) :
      (∑' u : {u : T // l u=n}, ENNReal.ofReal (f u)) =
        ENNReal.ofReal ((mesh t n)^(-g)) *
        area (⋃ u : {u : T // l u=n}, gridOpen t u.val.val) := by
    have e := measure_iUnion (μ:=area) (f:=fun u : {u : T // l u=n} => gridOpen t u.val.val)
      (fun a b ne => selectedDisjoint pt F (show a.val ≠ b.val from fun e => ne (Subtype.ext e)))
      (fun _ => measurableGrid _ _)
    rw [e,← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro u
    rw [gridArea pt,← ENNReal.ofReal_mul (by unfold mesh;positivity)]
    have e : u.val.val.level=n := u.property
    unfold f
    rw [e,← rpow_two,← rpow_add (by unfold mesh;positivity),show -g+2=2-g by ring]
  have fib0 : (∑' u : {u : T // l u=0}, ENNReal.ofReal (f u)) ≤ ENNReal.ofReal A := by
    rw [fiber]
    have sub : (⋃ u : {u : T // l u=0}, gridOpen t u.val.val) ⊆ F :=
      iUnion_subset fun u _ h => u.val.property.1 (gridOpenSub t _ h)
    unfold A
    rw [mesh,pow_zero,div_one,mul_comm (area F).toReal,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal finite]
    exact mul_le_mul_right (measure_mono sub) _
  have fibPos (n : ℕ) (pn : 0 < n) :
      (∑' u : {u : T // l u=n}, ENNReal.ofReal (f u)) ≤ ENNReal.ofReal (B*q^n) := by
    rw [fiber]
    let r := mesh t n
    have pr : 0 < r := by unfold r mesh;positivity
    let eqv : {u : T // l u=n} ≃ {u // selected t F u ∧ u.level=n} :=
      ⟨fun u => ⟨u.val.val,u.val.property,u.property⟩,fun u => ⟨⟨u.val,u.property.1⟩,u.property.2⟩,
      by intro u; rfl,by intro u; rfl⟩
    have e : (⋃ u : {u : T // l u=n}, gridOpen t u.val.val) =
        ⋃ u : {u // selected t F u ∧ u.level=n}, gridOpen t u.val := by
      ext z
      simp only [mem_iUnion]
      exact ⟨fun ⟨u,h⟩ => ⟨eqv u,h⟩,fun ⟨u,h⟩ => ⟨eqv.symm u,h⟩⟩
    rw [e]
    refine (mul_le_mul_right (levelArea pt op S E border n pn) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change r^(-g)*(64*r*(L+r*S.card)) ≤ B*q^n
    have rb : r ≤ t := div_le_self pt.le (one_le_pow₀ (by norm_num))
    have me : r^(1-g) = t^(1-g)*q^n := by
      unfold r mesh q
      rw [div_rpow pt.le (by positivity),← rpow_natCast,← rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        div_eq_mul_inv,← rpow_neg (by norm_num : (0:ℝ) ≤ 2),← rpow_natCast (2 ^ (-(1-g))) n,← rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
      congr 2
      ring
    have er : r^(-g)*r = r^(1-g) := by
      conv_lhs => arg 2; rw [← rpow_one r]
      rw [← rpow_add pr,show -g+1=1-g by ring]
    calc
      _ = 64*r^(1-g)*(L+r*S.card) := by rw [← er]; ring
      _ ≤ 64*r^(1-g)*(L+t*S.card) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ = _ := by unfold B; rw [me]; ring
  let major := fun n : ℕ => (if n=0 then A else 0)+B*q^n
  have pA : 0 ≤ A := by unfold A; positivity
  have nn (n) : 0 ≤ major n := by unfold major;split_ifs <;> positivity
  have hs₀ : Summable (fun n : ℕ => if n=0 then A else 0) := (hasSum_ite_eq 0 A).summable
  have hs₁ := (hasSum_geometric_of_lt_one pq.le ql).mul_left B
  have hs : Summable major := hs₀.add hs₁.summable
  have sumMajor : (∑' n, major n) = A+B/(1-q) := by
    have e : (∑' n : ℕ, if n=0 then A else 0) = A := by simp
    rw [hs₀.tsum_add hs₁.summable,e,hs₁.tsum_eq,div_eq_mul_inv]
  let F' := fun u : T => ENNReal.ofReal (f u)
  have h : (∑' u, F' u) ≤ ENNReal.ofReal (A+B/(1-q)) := by
    rw [← sumMajor,ENNReal.ofReal_tsum_of_nonneg nn hs,
      ← (Equiv.sigmaFiberEquiv l).tsum_eq F']
    change (∑' u : (n : ℕ) × {u : T // l u=n}, ENNReal.ofReal (f u.2.val)) ≤ _
    rw [ENNReal.tsum_sigma (fun n (u : {u : T // l u=n}) => ENNReal.ofReal (f u.val))]
    apply ENNReal.tsum_le_tsum
    intro n
    change (∑' u : {u : T // l u=n}, ENNReal.ofReal (f u)) ≤ ENNReal.ofReal (major n)
    by_cases z : n=0
    · subst n
      exact fib0.trans (ENNReal.ofReal_le_ofReal (by simp [major,pB]))
    exact (fibPos n (Nat.pos_of_ne_zero z)).trans (by simp [major,z])
  have fs : Summable f := by
    apply summable_of_sum_le fpos
    intro s
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A+B/(1-q))).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => fpos _)]
    exact (ENNReal.sum_le_tsum s).trans h
  refine ⟨fs,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ A+B/(1-q))).mp
  rw [ENNReal.ofReal_tsum_of_nonneg fpos fs]
  exact h
