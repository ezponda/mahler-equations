import RaySynchronizedScales
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! A scalar common-point version of the vanishing input for joint
Mahler lifting. Finite monomial gaps follow from the rational
subspace theorem. A total-degree cutoff pays for the analytic tail. -/
namespace ArticleI.Manuscript
open Finset Filter
open scoped BigOperators Topology

/-- Weight of a monomial at the point with coordinates (z^{u_i}). -/
def rayMonomialWeight {I : Type} [Fintype I] (u a : I → ℕ) : ℕ := ∑ i, u i * a i

theorem rayMonomialWeight_eventuallySeparated (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (hk : ∀ i, Tendsto (k i) atTop atTop)
    (a b : I → ℕ) (ne : a ≠ b) (B : ℤ) :
    ∀ᶠ t : ℕ in atTop, B < |(rayMonomialWeight (fun i => q i ^ k i t) a : ℤ) -
      rayMonomialWeight (fun i => q i ^ k i t) b| := by
  let c (i : I) := (a i : ℤ) - b i
  have cn : c ≠ 0 := by
    intro eq
    apply ne
    funext i
    have read : (a i : ℤ) - b i = 0 := congrFun eq i
    exact_mod_cast sub_eq_zero.mp read
  have eq (t : ℕ) :
      (rayMonomialWeight (fun i => q i ^ k i t) a : ℤ) -
        rayMonomialWeight (fun i => q i ^ k i t) b =
          ∑ i, c i * (q i : ℤ) ^ k i t := by
    unfold rayMonomialWeight
    push_cast
    simp only [c, sub_mul, sum_sub_distrib]
    simp_rw [mul_comm ((a _) : ℤ), mul_comm ((b _) : ℤ)]
  filter_upwards [rayPowerSum_eventually_abs_gt subspace q hq independent k hk c cn B]
    with t ht
  rwa [eq]

private theorem rayTailPowerComparison {b r : ℝ} (bp : 0 < b) (bl : b ≤ 1) (rp : 0 < r)
    {u d D W m : ℕ} (small : b^u ≤ r) (lead : m ≤ u*D) (outside : D+1 ≤ d)
    (weight : u*d ≤ W) :
    b^W / b^m ≤ (b^u / r^(D+1)) * r^d := by
  have exp : u*(d-(D+1)+1)+m ≤ W := by
    calc
      _ ≤ u*(d-(D+1)+1) + u*D := Nat.add_le_add_left lead _
      _ = u*d := by rw [← Nat.mul_add]; congr 1; omega
      _ ≤ _ := weight
  have ml : m ≤ W := by omega
  have Wsplit : W = (W-m)+m := by omega
  have read : b^W / b^m = b^(W-m) := by
    conv_lhs => rw [Wsplit, pow_add]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ bp.ne')
  calc
    _ = b^(W-m) := read
    _ ≤ b^(u*(d-(D+1)+1)) := pow_le_pow_of_le_one bp.le bl (by omega)
    _ = (b^u)^(d-(D+1))*b^u := by rw [pow_mul, pow_succ]
    _ ≤ r^(d-(D+1))*b^u :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg bp.le _) small _) (pow_nonneg bp.le _)
    _ = _ := by
      have re : r^d = r^(D+1) * r^(d-(D+1)) := by
        rw [← pow_add]; congr 1; omega
      rw [re]
      field_simp

/-- A nonzero absolutely convergent multivariate series is eventually
nonzero on the scalar common-point ray orbit. The finite proof is
uniform over the dominant monomial, which can vary with the index. -/
theorem rayNonvanishingOfComparablePowers (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (k : I → ℕ → ℕ) (hk : ∀ i, Tendsto (k i) atTop atTop)
    (C : ℕ) (hC : 1 ≤ C) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (compare : ∀ t i, u t ≤ q i ^ k i t ∧ q i ^ k i t ≤ C * u t)
    (b r : ℝ) (bp : 0 < b) (bl : b < 1) (rp : 0 < r)
    (c : (I → ℕ) → ℂ) (cn : c ≠ 0)
    (summable : Summable (fun a => ‖c a‖ * r^(∑ i, a i))) :
    ∀ᶠ t : ℕ in atTop, ∃ v : ℂ, v ≠ 0 ∧
      HasSum (fun a => c a * (b : ℂ)^rayMonomialWeight (fun i => q i ^ k i t) a) v := by
  classical
  let degree (a : I → ℕ) := ∑ i, a i
  let w (t : ℕ) := rayMonomialWeight (fun i => q i ^ k i t)
  have ex : ∃ a₀, c a₀ ≠ 0 := by
    by_contra! h
    exact cn (funext h)
  obtain ⟨a₀, a₀nz⟩ := ex
  let D := C * degree a₀
  let box : Finset (I → ℕ) := Fintype.piFinset fun _ => range (D+1)
  let H := box.filter fun e => c e ≠ 0
  have h₀ : a₀ ∈ H := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => mem_range.mpr ?_), a₀nz⟩
    have h : a₀ i ≤ degree a₀ := single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i)
    exact (h.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < C))).trans_lt (Nat.lt_succ_self _)
  have Hnonempty : H.Nonempty := ⟨a₀, h₀⟩
  obtain ⟨aMin, hMin, leMin⟩ := exists_min_image H (fun a => ‖c a‖) Hnonempty
  have pos : 0 < ‖c aMin‖ := norm_pos_iff.mpr (mem_filter.mp hMin).2
  have asym : Tendsto (fun n : ℕ => b^n) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one bp.le bl
  have tiny : 0 < ‖c aMin‖ / 3 := div_pos pos (by norm_num)
  have limFinite : Tendsto (fun n : ℕ => b^n * (∑ e ∈ H, ‖c e‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using asym.mul_const (∑ e ∈ H, ‖c e‖)
  obtain ⟨B, hB⟩ := (limFinite.eventually_lt_const tiny).exists
  have gaps : ∀ᶠ t : ℕ in atTop, ∀ e ∈ H, ∀ f ∈ H, e ≠ f →
      (B : ℤ) < |(w t e : ℤ) - w t f| := by
    apply (eventually_all_finset H).mpr
    intro e _
    apply (eventually_all_finset H).mpr
    intro f _
    by_cases ne : e = f
    · exact Eventually.of_forall fun _ h => (h ne).elim
    · filter_upwards [rayMonomialWeight_eventuallySeparated subspace q hq independent k hk e f ne B]
        with t ht _
      exact ht
  let M := ∑' a, ‖c a‖ * r^degree a
  have rapid : Tendsto (fun t => b^u t) atTop (𝓝 (0 : ℝ)) := asym.comp hu
  have tailSmall : ∀ᶠ t in atTop, b^u t / r^(D+1) * M < ‖c aMin‖/3 := by
    have lim := (rapid.div_const (r^(D+1))).mul_const M
    have limit : 0 / r^(D+1) * M < ‖c aMin‖/3 := by
      simpa only [zero_div, zero_mul] using tiny
    exact lim.eventually_lt_const limit
  have radius : ∀ᶠ t in atTop, b^u t ≤ r :=
    (rapid.eventually_lt_const rp).mono fun _ h => h.le
  filter_upwards [gaps, tailSmall, radius] with t gap smallTail inRadius
  obtain ⟨e, he, minE⟩ := exists_min_image H (w t) Hnonempty
  let m := w t e
  have hlead : m ≤ u t * D := by
    apply (minE a₀ h₀).trans
    unfold w rayMonomialWeight D degree
    rw [← Nat.mul_assoc, mul_comm (u t) C, mul_sum]
    exact sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (compare t j).2)
  have weight (a : I → ℕ) : u t * degree a ≤ w t a := by
    unfold degree w rayMonomialWeight
    rw [mul_sum]
    exact sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (compare t j).1)
  let g (a : I → ℕ) := c a * (b : ℂ)^w t a / (b : ℂ)^m
  have normG (a : I → ℕ) : ‖g a‖ = ‖c a‖ * b^w t a / b^m := by
    simp [g, norm_pow, Complex.norm_real, abs_of_pos bp]
  have major (a : I → ℕ) : b^w t a ≤ r^degree a := by
    calc
      _ ≤ b^(u t * degree a) := pow_le_pow_of_le_one bp.le bl.le (weight a)
      _ = (b ^ u t)^degree a := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg bp.le _) inRadius _
  have sG : Summable fun a => ‖g a‖ := by
    apply (summable.div_const (b^m)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro a
    rw [normG]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (major a) (norm_nonneg _))
      (pow_nonneg bp.le _)
  have leadTerm : g e = c e := mul_div_cancel_right₀ _ (pow_ne_zero _ (by exact_mod_cast bp.ne'))
  have finiteBound : ‖∑ a ∈ H.erase e, g a‖ < ‖c aMin‖ / 3 := by
    refine (norm_sum_le _ _).trans_lt (?_ : (∑ a ∈ H.erase e, ‖g a‖) < ‖c aMin‖ / 3)
    refine lt_of_le_of_lt ?_ hB
    rw [mul_sum]
    apply (sum_le_sum (g := fun a => b^B * ‖c a‖) ?_).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => by positivity))
    intro a ha
    obtain ⟨ne, mem⟩ := mem_erase.mp ha
    have lm : m ≤ w t a := minE a mem
    have nonneg : 0 ≤ (w t a : ℤ) - m := sub_nonneg.mpr (by exact_mod_cast lm)
    have bd := gap a mem e he ne
    change (B : ℤ) < |(w t a : ℤ) - m| at bd
    rw [abs_of_nonneg nonneg] at bd
    have dist : B ≤ w t a - m := by omega
    have read : w t a = (w t a - m) + m := by omega
    have ratio : b^w t a / b^m = b^(w t a-m) := by
      conv_lhs => rw [read, pow_add]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ bp.ne')
    rw [normG, mul_div_assoc, ratio, mul_comm (b^B)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one bp.le bl.le dist) (norm_nonneg _)
  have tailDom (a : {a : I → ℕ // a ∉ H}) :
      ‖g a‖ ≤ (b^u t / r^(D+1)) * (‖c a‖ * r^degree a) := by
    by_cases zero : c a = 0
    · simp [g, zero]
    have outside : ¬ a.val ∈ box := fun inBox => a.property (mem_filter.mpr ⟨inBox, zero⟩)
    have beyond : D+1 ≤ degree a := by
      by_contra! near
      apply outside
      apply Fintype.mem_piFinset.mpr
      intro i
      exact mem_range.mpr ((single_le_sum (fun j _ => Nat.zero_le _) (mem_univ i) :
        a.val i ≤ degree a).trans_lt near)
    rw [normG, mul_div_assoc]
    have key := mul_le_mul_of_nonneg_left
      (rayTailPowerComparison bp bl.le rp inRadius hlead beyond (weight a)) (norm_nonneg (c a))
    calc _ ≤ _ := key
         _ = _ := by ring
  have tailBound : ‖∑' (a : {a : I → ℕ // a ∉ H}), g a‖ < ‖c aMin‖ / 3 := by
    apply ((norm_tsum_le_tsum_norm (sG.subtype _)).trans ?_).trans_lt smallTail
    have base := summable.mul_left (b^u t / r^(D+1))
    have part := (sG.subtype (fun a => a ∉ H)).tsum_le_tsum tailDom (base.subtype _)
    refine part.trans ?_
    have l := base.tsum_subtype_le _ {a | a ∉ H} (fun _ => by positivity)
    change _ ≤ (b^u t / r^(D+1)) * (∑' a, ‖c a‖ * r^degree a)
    rw [← tsum_mul_left]
    exact l
  let f (a : I → ℕ) := c a * (b : ℂ)^w t a
  have dfn : (b : ℂ)^m ≠ 0 := pow_ne_zero _ (by exact_mod_cast bp.ne')
  have sgf : (fun a => g a * (b : ℂ)^m) = f := by
    funext a
    exact div_mul_cancel₀ _ dfn
  have sf : Summable f := sgf ▸ sG.of_norm.mul_right _
  refine ⟨∑' a, f a, ?_, sf.hasSum⟩
  intro zero
  have total : (∑' a, g a) * (b : ℂ)^m = 0 := by
    rw [← tsum_mul_right, sgf]
    exact zero
  have sumZero := (mul_eq_zero.mp total).resolve_right dfn
  have split := sG.of_norm.sum_add_tsum_compl (s := H)
  rw [← sum_erase_add _ _ he, leadTerm, sumZero] at split
  change (∑ a ∈ H.erase e, g a) + c e + (∑' (a : {a : I → ℕ // a ∉ H}), g a) = 0 at split
  have eq : c e = -(∑ a ∈ H.erase e, g a) - ∑' (a : {a : I → ℕ // a ∉ H}), g a := by
    linear_combination split
  have final : ‖c e‖ ≤ ‖∑ a ∈ H.erase e, g a‖ +
      ‖∑' (a : {a : I → ℕ // a ∉ H}), g a‖ := by
    conv_lhs => rw [eq]
    exact (norm_sub_le _ _).trans_eq (by rw [norm_neg])
  have lower := leMin e he
  linarith

/-- At the scheduled depths in §6.2, all hypotheses of the scalar
nonvanishing argument follow from the fixed bases and convergence. -/
theorem synchronizedRayNonvanishing (subspace : RationalPadicSubspaceTheorem)
    {I : Type} [Fintype I] [Nonempty I] (q : I → ℕ) (hq : ∀ i, 2 ≤ q i)
    (independent : ∀ i j, i ≠ j → ∀ m n : ℕ, 0 < m → 0 < n → q i ^ m ≠ q j ^ n)
    (b r : ℝ) (bp : 0 < b) (bl : b < 1) (rp : 0 < r)
    (c : (I → ℕ) → ℂ) (cn : c ≠ 0)
    (summable : Summable (fun a => ‖c a‖ * r^(∑ i, a i))) :
    ∀ᶠ t : ℕ in atTop, ∃ v : ℂ, v ≠ 0 ∧
      HasSum (fun a => c a * (b : ℂ)^
        rayMonomialWeight (fun i => q i ^ synchronizedRayDepth (q i) t) a) v := by
  obtain ⟨C, u, hC, hu, compare⟩ := synchronizedRayCommonScale q hq
  exact rayNonvanishingOfComparablePowers subspace q hq independent
    (fun i => synchronizedRayDepth (q i)) (fun i => synchronizedRayDepth_tendsto (hq i))
    C hC u hu compare b r bp bl rp c cn summable

end ArticleI.Manuscript
