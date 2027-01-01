import ArticleOne.I4DescensoSpecialization

/-! The recurrence at the least dilation, with coefficient norms taken in the
target field. The geometric majorants use real radii, even for discrete norms. -/
namespace I4Descenso.Specialization
open ArticleI Polynomial
noncomputable section

variable {E : Type*} [NormedField E] (σ : ArticleI.K →+* E)

def RadialConvergence (f : Series) :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → Summable (fun n => ‖σ (PowerSeries.coeff n f)‖ * r^n)

def component (σ : ArticleI.K →+* E) (f : Series) (n : ℕ) := σ (PowerSeries.coeff n f)

theorem atMinimum (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0) :
    ∃ a ∈ P.support, 0 < index S a ∧
      (∀ j ∈ P.support.erase a, index S a < index S j) ∧
      ∀ (f : Series) (n : ℕ),
      σ (P.coeff a) * component σ f n =
        component σ (applyOp S P f) (index S a * n) -
          ∑ j ∈ P.support.erase a, σ (P.coeff j) *
            component σ (V (index S j) f) (index S a * n) := by
  obtain ⟨a,ha,hm⟩ := Finset.exists_min_image _ (index S) (MvPolynomial.support_nonempty.mpr hp)
  refine ⟨a,ha,indexPos hs _,?_,?_⟩
  · intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hm _ hj) (fun eq => hne (indexInj hs eq.symm))
  · intro f n
    unfold component applyOp
    rw [← Finset.sum_erase_add _ _ ha,map_add,map_sum,map_add,map_sum]
    simp only [PowerSeries.coeff_smul,smul_eq_mul,map_mul,V,PowerSeries.coeff_mk,
      dvd_mul_right,ite_true,add_sub_cancel_left,Nat.mul_div_cancel_left _ (indexPos hs a)]

theorem normUnity {z : E} {m : ℕ} (hm : 0 < m) (h : z^m = 1) : ‖z‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp
  rw [← norm_pow,h,norm_one,one_pow]

theorem convMul {f g : Series} (hf : RadialConvergence σ f) (hg : RadialConvergence σ g) : RadialConvergence σ (f*g) := by
  intro r nr lr
  let u n := ‖σ (PowerSeries.coeff n f)‖ * r^n
  let v n := ‖σ (PowerSeries.coeff n g)‖ * r^n
  have su : Summable u := hf r nr lr
  have sv : Summable v := hg r nr lr
  have nu (n : ℕ) : 0 ≤ u n := mul_nonneg (norm_nonneg _) (pow_nonneg nr _)
  have nv (n : ℕ) : 0 ≤ v n := mul_nonneg (norm_nonneg _) (pow_nonneg nr _)
  refine (summable_sum_mul_antidiagonal_of_summable_mul
    (Summable.mul_of_nonneg su sv nu nv)).of_nonneg_of_le (fun _ => by positivity) ?_
  intro n
  rw [PowerSeries.coeff_mul, map_sum]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg nr _)).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  dsimp [u,v]
  rw [map_mul, norm_mul, ← Finset.mem_antidiagonal.mp hp, pow_add]
  exact le_of_eq (by ring)

theorem convPoly (N : K[X]) : RadialConvergence σ (N : Series) := by
  intro r _ _
  apply summable_of_ne_finset_zero (s := N.support)
  intro n hn
  simp [Polynomial.coeff_coe, notMem_support_iff.mp hn]

theorem geometricConverges {w : K} (hw : ‖σ w‖ = 1) :
    RadialConvergence σ (geometricInverse w) := by
  intro r nr lr
  simpa only [geometricInverse,PowerSeries.coeff_mk,map_mul,map_neg,map_inv₀,map_pow,
    norm_mul,norm_pow,norm_neg,norm_inv,hw,inv_one,one_pow,one_mul] using
    summable_geometric_of_lt_one nr lr

theorem inverseConverges (D : K[X]) (h0 : D.eval 0 ≠ 0) (h : Cyclotomic D) :
    ∃ B : Series, (D : Series) * B = 1 ∧ RadialConvergence σ B := by
  let : IsAlgClosed K := (IsAlgClosed.algebraicClosure_eq_bot_iff K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  by_cases hc : D.degree = 0
  · have eq := eq_C_of_degree_eq_zero hc
    let a := D.coeff 0
    have ha : a ≠ 0 := by rw [← coeff_zero_eq_eval_zero] at h0; exact h0
    refine ⟨(C a⁻¹ : K[X]),?_,convPoly σ _⟩
    conv_lhs => lhs; rw [eq]
    rw [← coe_mul,← map_mul]
    simp [a,show D.coeff 0 ≠ 0 from ha]
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_root D hc
  obtain ⟨E,hE⟩ := dvd_iff_isRoot.mpr hw
  change D.eval w = 0 at hw
  have hn := h0
  rw [hE,eval_mul] at hn
  have he := right_ne_zero_of_mul hn
  have nz : E ≠ 0 := by intro e; simp [e] at he
  have hcycl : Cyclotomic E := by
    intro z hz
    apply h z
    rw [hE,eval₂_mul,hz,mul_zero]
  have lt : E.natDegree < D.natDegree := by
    rw [hE,natDegree_mul (X_sub_C_ne_zero _) nz,natDegree_X_sub_C]
    omega
  obtain ⟨B,hB,cv⟩ := inverseConverges E he hcycl
  obtain ⟨m,hm,pow⟩ := h (embed w) (by rw [eval₂_at_apply,hw,map_zero])
  have nw : w ≠ 0 := by intro e; subst w; exact h0 hw
  have unity : (σ w)^m = 1 := by
    have root : w^m = 1 := embed.injective (by simpa only [map_pow, map_one] using pow)
    rw [← map_pow,root,map_one]
  refine ⟨geometricInverse w * B,?_,convMul σ (geometricConverges σ (normUnity hm unity)) cv⟩
  rw [hE,coe_mul,mul_mul_mul_comm,geometricIdentity nw,hB,one_mul]
termination_by D.natDegree

theorem rhsConverges {R : Series} (h : AllowedRHS R) : RadialConvergence σ R := by
  obtain ⟨_,N,D,⟨h0,hD⟩,h⟩ := h
  obtain ⟨B,hB,cv⟩ := inverseConverges σ D h0 h
  have eq : R = (N : Series) * B := by
    rw [← hD,mul_comm (D : Series),mul_assoc,hB,mul_one]
  rw [eq]
  exact convMul σ (convPoly σ _) cv
theorem rhsBound {R : Series} (h : RadialConvergence σ R) {s : ℝ} (hs : 0 < s) (ht : s < 1)
    {m : ℕ} (hm : 0 < m) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, ‖component σ R (m*n)‖ * s^n ≤ A := by
  let r := s ^ (m : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hs _
  have lt : r < 1 := Real.rpow_lt_one hs.le ht (by positivity)
  have sum := h r hr.le lt
  refine ⟨∑' i, ‖component σ R i‖ * r^i, tsum_nonneg (fun _ => by positivity), ?_⟩
  intro n
  have e := sum.le_tsum (m*n) (fun i _ => mul_nonneg
    (norm_nonneg (σ (PowerSeries.coeff i R))) (pow_nonneg hr.le i))
  have eq : r^m = s := Real.rpow_inv_natCast_pow hs.le hm.ne'
  rw [pow_mul,eq] at e
  exact e

theorem dilateBound {s B : ℝ} {m j n k : ℕ} {f : Series}
    (hs : 0 < s) (ht : s < 1) (hb : 0 ≤ B)
    (hj : m < j) (hn : (m+1)*k ≤ n) (hk : 0 < k)
    (ih : ∀ i < n, ‖component σ f i‖ * s^i ≤ B) :
    ‖component σ (V j f) (m*n)‖ * s^n ≤ B * s^k := by
  have lt := earlierIndex hj hn
  unfold component V
  rw [PowerSeries.coeff_mk]
  split
  · let i := m*n/j
    change ‖component σ f i‖ * s^n ≤ _
    calc
      _ ≤ ‖component σ f i‖ * s^(i+k) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le ht.le lt) (norm_nonneg _)
      _ ≤ B * s^k := by
        rw [pow_add,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (ih i (by unfold i; omega)) (by positivity)
  · rw [map_zero,norm_zero,zero_mul]
    positivity

theorem coefficientBound {S : Alphabet} {f : Series} {P : MvPolynomial S K}
    (hs : PrimeSet S) (hp : P ≠ 0) (h : RadialConvergence σ (applyOp S P f))
    {s : ℝ} (pos : 0 < s) (lt : s < 1) :
    ∃ B : ℝ, ∀ n : ℕ, ‖component σ f n‖ * s^n ≤ B := by
  obtain ⟨a,ha,hm,hl,eq⟩ := atMinimum σ hs hp
  let m := index S a
  let T := P.support.erase a
  let c := ‖σ (P.coeff a)‖
  let W := ∑ j ∈ T, ‖σ (P.coeff j)‖
  have hc : 0 < c := norm_pos_iff.mpr ((_root_.map_ne_zero σ).mpr
    (MvPolynomial.mem_support_iff.mp ha))
  have hw : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨A,hA,hR⟩ := rhsBound σ h pos lt hm
  obtain ⟨k₀,hk₀⟩ := exists_pow_lt_of_lt_one (show 0 < (c/2)/(W+1) by positivity) lt
  let k := k₀+1
  have hk : 0 < k := by unfold k; omega
  have tiny : W * s^k ≤ c / 2 := by
    have e := (lt_div_iff₀ (show 0 < W+1 by positivity)).mp hk₀
    rw [mul_comm] at e
    exact le_trans (mul_le_mul (by linarith : W ≤ W+1)
      (pow_le_pow_of_le_one pos.le lt.le (show k₀ ≤ k by unfold k; omega))
      (by positivity) (by positivity)) e.le
  let t := (m+1)*k
  let base := ∑ i ∈ Finset.range t, ‖component σ f i‖ * s^i
  let B := 2*A/c + base
  have basePos : 0 ≤ base := Finset.sum_nonneg fun _ _ => by positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have room : 2*A ≤ c*B := by
    rw [show B = 2*A/c + base from rfl, mul_add,mul_div_cancel₀ _ hc.ne']
    exact le_add_of_nonneg_right (mul_nonneg hc.le basePos)
  refine ⟨B,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < t
    · exact le_trans (Finset.single_le_sum (f := fun i => ‖component σ f i‖ * s^i)
        (fun i _ => by positivity) (Finset.mem_range.mpr small))
        (le_add_of_nonneg_left (by positivity : 0 ≤ 2*A/c))
    let g (j : S →₀ ℕ) := σ (P.coeff j) * component σ (V (index S j) f) (m*n)
    have tail : ‖∑ j ∈ T, g j‖ * s^n ≤ W * (B * s^k) := by
      apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le T g) (pow_nonneg pos.le _))
      unfold W
      rw [Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      rw [show g j = _ from rfl,norm_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (dilateBound σ pos lt hb (hl j hj) (le_of_not_gt small) hk ih) (norm_nonneg _)
    apply le_of_mul_le_mul_left _ hc
    calc
      c * (‖component σ f n‖ * s^n) =
          ‖component σ (applyOp S P f) (m*n) - ∑ j ∈ T, g j‖ * s^n := by
        unfold c
        rw [← mul_assoc,← norm_mul,eq]
      _ ≤ ‖component σ (applyOp S P f) (m*n)‖ * s^n + ‖∑ j ∈ T, g j‖ * s^n := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
      _ ≤ A + W * (B * s^k) := add_le_add (hR n) tail
      _ ≤ c * B := by
        have hsmall := mul_le_mul_of_nonneg_right tiny hb
        rw [mul_left_comm W,← mul_assoc B,mul_comm B W]
        nlinarith

theorem converges {S : Alphabet} {f : Series} (h : SolutionOn S f) : Converges σ f := by
  obtain ⟨hs,_,P,hp,hr⟩ := h
  intro z hz
  obtain ⟨s,hsz,lt⟩ := exists_between hz
  have pos := lt_of_le_of_lt (norm_nonneg z) hsz
  obtain ⟨B,hB⟩ := coefficientBound σ hs hp (rhsConverges σ hr) pos lt
  have sum := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) pos.le)
    ((div_lt_one pos).mpr hsz)).mul_left B
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ sum
  intro n
  rw [term,norm_mul,norm_pow]
  calc
    _ = (‖component σ f n‖ * s^n) * (‖z‖/s)^n := by
      unfold component
      rw [mul_assoc,← mul_pow,mul_div_cancel₀ _ pos.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (hB n) (by positivity)

end
end I4Descenso.Specialization
