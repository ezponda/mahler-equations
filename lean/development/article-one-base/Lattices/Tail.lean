import Lattices.Stage
/-! Values are defined by the absolutely convergent Taylor series with
coefficients from Germs. Bounds are uniform in the label and dilation. -/
noncomputable section
namespace ShortB
open scoped Classical
open Filter Topology
variable {ι E : Type} [Field E] [Algebra E ℂ]

def term (I : Set ℕ) (n : ℕ) (z : ℂ) (j : ℕ) : ℂ := z^j * column ℂ I n j
def value (I : Set ℕ) (n : ℕ) (z : ℂ) := ∑' j, term I n z j

lemma map_column (I : Set ℕ) (n m : ℕ) :
    algebraMap E ℂ (column E I n m) = column ℂ I n m := by
  simp [column,weights,chi,apply_ite]

lemma column_bound (I : Set ℕ) (n j : ℕ) : ‖column ℂ I n j‖ ≤ (j:ℝ) := by
  unfold column
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ j.divisors, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro d _
      simp only [weights,chi,MonoidHom.coe_mk,OneHom.coe_mk]
      split_ifs <;> simp
    _ ≤ _ := by simpa using Nat.card_divisors_le_self j

lemma major {r : ℝ} (h : 0 ≤ r) (hr : r < 1) :
    Summable fun j : ℕ => (j:ℝ) * r^j := by
  simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs,abs_of_nonneg h])

lemma term_bound (I : Set ℕ) (n j : ℕ) (z : ℂ) :
    ‖term I n z j‖ ≤ (j:ℝ)*‖z‖^j := by
  rw [term,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (column_bound I n j) (by positivity)

lemma summable_term (I : Set ℕ) (n : ℕ) {z : ℂ} (h : ‖z‖ < 1) :
    Summable (term I n z) :=
  .of_norm_bounded (major (norm_nonneg _) h) (fun j => term_bound I n j z)

/-- The displayed value really is T_I at the n-th power. -/
theorem value_dilate (I : Set ℕ) {n : ℕ} (hn : 0 < n) (z : ℂ) :
    value I n z = value I 1 (z^n) := by
  have inj : Function.Injective (fun j : ℕ => n*j) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left hn h
  have sub : Function.support (term I n z) ⊆ Set.range (fun j => n*j) := by
    intro m hm
    by_cases h : n ∣ m
    · exact ⟨m/n,Nat.mul_div_cancel' h⟩
    exfalso
    apply hm
    simpa [term] using congrArg (fun u : ℂ => z^m*u) (no_shift (K := ℂ) I 1 m h)
  unfold value
  rw [← inj.tsum_eq sub]
  apply tsum_congr
  intro j
  have e : column ℂ I n (n*j) = column ℂ I 1 j := by simpa using shift (K := ℂ) hn I 1 j
  simp only [term,pow_mul,e]

def mass (r : ℝ) := ∑' j : ℕ, (j:ℝ)*r^j

theorem uniform_tail (I : Set ℕ) (n L : ℕ) {z : ℂ} {r : ℝ}
    (lt : ‖z‖ < r) (hr : r < 1) :
    ‖value I n z - ∑ j ∈ Finset.range L, term I n z j‖ ≤
      mass r * (‖z‖/r)^L := by
  have rp : 0 < r := (norm_nonneg _).trans_lt lt
  have t := summable_term I n (lt.trans hr)
  let a := ‖z‖/r
  have an : 0 ≤ a := by unfold a; positivity
  have al : a ≤ 1 := (div_le_one rp).mpr lt.le
  let f (j : ℕ) := (j:ℝ)*r^j*a^L
  have fs : Summable f := (major rp.le hr).mul_right _
  have sub : Summable fun j : ℕ => f (j+L) := by
    exact fs.comp_injective (i := fun j => j+L) (fun _ _ h => Nat.add_right_cancel h)
  have bd (j : ℕ) : ‖term I n z (j+L)‖ ≤ f (j+L) := by
    apply (term_bound I n (j+L) z).trans
    have e : ‖z‖ = r*a := by unfold a; field_simp
    calc
      _ = ((j+L:ℕ):ℝ)*r^(j+L)*a^(j+L) := by rw [mul_assoc,← mul_pow]; rw [← e]
      _ ≤ f (j+L) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one an al (Nat.le_add_left _ _)) (by positivity)
  have hs := sub.of_nonneg_of_le (fun j => norm_nonneg _) bd
  unfold value
  rw [← t.sum_add_tsum_nat_add L,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum bd sub).trans ?_)
  have e : mass r * (‖z‖/r)^L = ∑' j : ℕ, f j := by
    exact ((major rp.le hr).tsum_mul_right _).symm
  rw [e,← fs.sum_add_tsum_nat_add L]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => by unfold f; positivity)

theorem radius {a : ℝ} (ha : 0 < a) (lt : a < 1) (d : ℕ) :
    ∃ r : ℝ, a < r ∧ r < 1 ∧ (a/r)^(d+2) ≤ a^(d+1) := by
  have t : Tendsto (fun r : ℝ => r^(d+2)) (𝓝 1) (𝓝 1) := by
    simpa only [id_eq,one_pow] using (tendsto_id (α := ℝ) (x := 𝓝 1)).pow (d+2)
  obtain ⟨r,h1,h2,h3⟩ := ((frequently_lt_nhds (1:ℝ)).and_eventually
    ((eventually_gt_nhds lt).and (t.eventually_const_lt lt))).exists
  have pos := ha.trans h2
  refine ⟨r,h2,h1,?_⟩
  rw [div_pow,div_le_iff₀ (by positivity),pow_succ a (d+1)]
  exact mul_le_mul_of_nonneg_left h3.le (by positivity)

end ShortB
