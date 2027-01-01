import ArticleOne.I4ContactoAngleDyadic
open Real MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

def gridLineFree (t : ℝ) (z : ℝ × ℝ) :=
  ∀ (n : ℕ) (j : ℤ), z.1 ≠ (j:ℝ)*mesh t n ∧ z.2 ≠ (j:ℝ)*mesh t n

theorem aeGridLineFree (t : ℝ) : ∀ᵐ z ∂area, gridLineFree t z := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro j
  let a := (j:ℝ)*mesh t n
  have x : ∀ᵐ z : ℝ × ℝ ∂area, z.1 ≠ a := by
    rw [ae_iff]
    have e : {z : ℝ × ℝ | ¬ z.1 ≠ a} = {a} ×ˢ univ := by ext z; simp
    rw [e,area,Measure.prod_prod,measure_singleton,zero_mul]
  have y : ∀ᵐ z : ℝ × ℝ ∂area, z.2 ≠ a := by
    rw [ae_iff]
    have e : {z : ℝ × ℝ | ¬ z.2 ≠ a} = univ ×ˢ {a} := by ext z; simp
    rw [e,area,Measure.prod_prod,measure_singleton,mul_zero]
  exact x.and y

lemma gridPoint {t : ℝ} (pt : 0 < t) (z : ℝ × ℝ) (h : gridLineFree t z) (n : ℕ) :
    ∃ u : GridSquare, u.level=n ∧ z ∈ gridOpen t u := by
  let a := mesh t n
  have p : 0 < a := by unfold a mesh;positivity
  let i := ⌊z.1/a⌋
  let j := ⌊z.2/a⌋
  refine ⟨⟨n,i,j⟩,rfl,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · exact lt_of_le_of_ne ((le_div_iff₀ p).mp (Int.floor_le _)) (h n i).1.symm
  · exact (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)
  · exact lt_of_le_of_ne ((le_div_iff₀ p).mp (Int.floor_le _)) (h n j).2.symm
  exact (div_lt_iff₀ p).mp (Int.lt_floor_add_one _)

lemma gridClose (t : ℝ) (u : GridSquare) {z w : ℝ × ℝ}
    (a : z ∈ gridBox t u) (b : w ∈ gridBox t u) : dist z w ≤ mesh t u.level := by
  change _ ∧ _ at a b
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  exact ⟨⟨by linarith [a.1.1,b.1.2],by linarith [a.1.2,b.1.1]⟩,
    ⟨by linarith [a.2.1,b.2.2],by linarith [a.2.2,b.2.1]⟩⟩

theorem gridCover {t : ℝ} (pt : 0 < t) {F : Set (ℝ × ℝ)} (op : IsOpen F) :
    F ≤ᵐ[area] ⋃ u : {u // selected t F u}, gridOpen t u.val := by
  filter_upwards [aeGridLineFree t] with z h hz
  obtain ⟨δ,pδ,ball⟩ := Metric.isOpen_iff.mp op z hz
  have small : Tendsto (mesh t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  obtain ⟨n,hn⟩ := (small.eventually (gt_mem_nhds pδ)).exists
  obtain ⟨u,lv,hz'⟩ := gridPoint pt z h n
  have sub : gridBox t u ⊆ F := by
    intro w hw
    exact ball ((gridClose t u hw (gridOpenSub t u hz')).trans_lt (by simpa only [lv] using hn))
  let good (n : ℕ) := ∃ v, v.level = n ∧ z ∈ gridBox t v ∧ gridBox t v ⊆ F
  have ex : ∃ n, good n := ⟨n,u,lv,gridOpenSub t u hz',sub⟩
  obtain ⟨v,e,hv,hsub⟩ := Nat.find_spec ex
  have sel : selected t F v := by
    refine ⟨hsub,fun w lt fits contain => ?_⟩
    have le := Nat.find_min' ex (show good w.level from ⟨w,rfl,contain hv,fits⟩)
    omega
  have inside : z ∈ gridOpen t v := by
    exact ⟨⟨lt_of_le_of_ne hv.1.1 (h _ _).1.symm,lt_of_le_of_ne hv.1.2
      (by rw [← Int.cast_one,← Int.cast_add]; exact (h _ _).1)⟩,
      ⟨lt_of_le_of_ne hv.2.1 (h _ _).2.symm,lt_of_le_of_ne hv.2.2
        (by rw [← Int.cast_one,← Int.cast_add];exact (h _ _).2)⟩⟩
  exact Set.mem_iUnion.mpr ⟨⟨v,sel⟩,inside⟩
