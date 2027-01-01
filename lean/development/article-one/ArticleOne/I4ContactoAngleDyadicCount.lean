import ArticleOne.I4ContactoAngleDyadicBoundary
open Real MeasureTheory Set Finset
open scoped ENNReal Classical
namespace I4Contacto.Angles
noncomputable section

structure Edge where
  point : ℝ → ℝ × ℝ
  length : ℝ
  nonneg : 0 ≤ length
  lip : ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
    dist (point a) (point b) ≤ length*|a-b|

lemma ballArea (z : ℝ × ℝ) (r : ℝ) (p : 0 ≤ r) :
    area (Metric.ball z r) = ENNReal.ofReal (4*r^2) := by
  have e : Metric.ball z r = Metric.ball z.1 r ×ˢ Metric.ball z.2 r := by
    ext x
    simp [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  rw [e,area,Measure.prod_prod,volume_ball,volume_ball,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

lemma edgeCover (E : Edge) {r : ℝ} (pr : 0 < r) :
    ∃ n : ℕ, (n:ℝ) ≤ E.length/r+1 ∧
      ∀ a ∈ Icc (0:ℝ) 1, ∃ i ∈ range n, dist (E.point a) (E.point (i/n)) ≤ r := by
  let n := ⌊E.length/r⌋₊+1
  have np : 0 < n := by unfold n;omega
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have nlo : E.length/r < n := by unfold n;push_cast;exact Nat.lt_floor_add_one _
  refine ⟨n,by unfold n;push_cast;linarith [Nat.floor_le (div_nonneg E.nonneg pr.le)],?_⟩
  rintro a ⟨a₀,a₁⟩
  let i := min ⌊a*n⌋₊ (n-1)
  have il : i < n := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have lo : (i:ℝ) ≤ a*n :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg a₀ nr.le))
  have hi : a*n ≤ (i:ℝ)+1 := by
    by_cases h : ⌊a*n⌋₊ ≤ n-1
    · simpa only [i,min_eq_left h] using (Nat.lt_floor_add_one (a*n)).le
    have e : ((n-1:ℕ):ℝ)+1=n := by rw [Nat.cast_sub (by omega)];simp
    rw [show i=n-1 from min_eq_right (by omega),e]
    nlinarith
  have z : (i:ℝ)/n ≤ a := (div_le_iff₀ nr).mpr lo
  have v : a-(i:ℝ)/n ≤ 1/n := by
    apply (le_div_iff₀ nr).mpr
    rw [sub_mul,div_mul_cancel₀ _ nr.ne']
    linarith
  refine ⟨i,mem_range.mpr il,(E.lip a ⟨a₀,a₁⟩ _ ⟨by positivity,z.trans a₁⟩).trans ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr z)]
  exact (mul_le_mul_of_nonneg_left v E.nonneg).trans
    (by rw [mul_one_div,div_le_iff₀ nr]; exact ((div_lt_iff₀ pr).mp nlo).le.trans_eq (by ring))

lemma neighborhoodArea {ι : Type} (S : Finset ι) (E : ι → Edge) {r : ℝ} (pr : 0 < r)
    (F : Set (ℝ × ℝ))
    (near : ∀ x ∈ F, ∃ i ∈ S, ∃ a ∈ Icc (0:ℝ) 1, dist x ((E i).point a) ≤ 2*r) :
    area F ≤ ENNReal.ofReal (64*r*((∑ i ∈ S, (E i).length)+r*S.card)) := by
  classical
  choose n nb cover using fun i => edgeCover (E i) pr
  let U := S.sigma fun i => range (n i)
  let balls (k : Sigma fun _ : ι => ℕ) := Metric.ball ((E k.1).point (k.2/n k.1)) (4*r)
  have sub : F ⊆ ⋃ k ∈ U, balls k := by
    intro x hx
    obtain ⟨i,hi,a,ha,e⟩ := near x hx
    obtain ⟨k,hk,h⟩ := cover i a ha
    exact Set.mem_iUnion₂.mpr ⟨⟨i,k⟩,mem_sigma.mpr ⟨hi,hk⟩,
      (dist_triangle _ _ _).trans_lt (by linarith)⟩
  refine (measure_mono sub).trans ((measure_biUnion_finset_le U _).trans ?_)
  have e : ∑ k ∈ U, area (balls k) = ENNReal.ofReal ((U.card:ℝ)*(64*r^2)) := by
    simp only [balls,ballArea _ _ (by positivity : 0 ≤ 4*r),
      show 4*(4*r)^2=64*r^2 by ring,sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [e]
  apply ENNReal.ofReal_le_ofReal
  have le : (U.card:ℝ) ≤ (∑ i ∈ S, (E i).length)/r + S.card := by
    unfold U
    rw [card_sigma,Nat.cast_sum,Finset.sum_div]
    simp only [card_range]
    exact (sum_le_sum fun i _ => nb i).trans_eq (by simp [sum_add_distrib])
  have z := mul_le_mul_of_nonneg_right le (show 0 ≤ 64*r^2 by positivity)
  have eq : ((∑ i ∈ S, (E i).length)/r+(S.card:ℝ))*(64*r^2) =
      64*r*((∑ i ∈ S, (E i).length)+r*S.card) := by field_simp <;> ring
  exact z.trans_eq eq

theorem levelArea {t : ℝ} (pt : 0 < t) {F : Set (ℝ × ℝ)} (op : IsOpen F)
    {ι : Type} (S : Finset ι) (E : ι → Edge)
    (border : frontier F ⊆ ⋃ i ∈ S, (E i).point '' Icc (0:ℝ) 1)
    (n : ℕ) (pn : 0 < n) :
    area (⋃ u : {u // selected t F u ∧ u.level=n}, gridOpen t u.val) ≤
      ENNReal.ofReal (64*mesh t n*((∑ i ∈ S, (E i).length)+mesh t n*S.card)) := by
  have p : 0 < mesh t n := by unfold mesh;positivity
  apply neighborhoodArea S E p
  intro x hx
  obtain ⟨u,hu⟩ := Set.mem_iUnion.mp hx
  have pos : 0 < u.val.level := by rw [u.property.2];exact pn
  obtain ⟨z,hz,dist⟩ := gridTouchesFrontier pt op u.property.1 pos
  obtain ⟨i,hi,a,ha,e⟩ := Set.mem_iUnion₂.mp (border hz)
  have zEq : (E i).point a=z := e
  have d := dist x (gridOpenSub t _ hu)
  refine ⟨i,hi,a,ha,?_⟩
  rw [zEq]
  simpa only [u.property.2] using d
