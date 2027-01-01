import Lattices.Algebraics
namespace Cert
open Filter Topology ArticleI

theorem slope {r : ℝ} (pos : 0 ≤ r) (lt : r < 1) (C : ℝ) :
    ∃ D : ℕ, ∀ t : ℕ, C * r^(D*(t+1)) ≤ tol (t+1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one pos lt
  have e := h.const_mul C
  rw [mul_zero] at e
  obtain ⟨D,a,b⟩ := ((h.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)).and
    (e.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  refine ⟨D,fun t => ?_⟩
  rw [pow_mul,pow_succ',← mul_assoc,tol,pow_succ']
  exact mul_le_mul b.le (pow_le_pow_left₀ (pow_nonneg pos _) a.le _) (by positivity)
    (by norm_num)

def cut (D : ℕ) (u : ℕ → Name) : Name := fun t => total u (D*(t+1)) (t+1)
lemma cut_ok {D : ℕ} {u : ℕ → Name} {f : ℕ → ℂ} {x : ℂ}
    (terms : ∀ i, Rep (u i) (f i))
    (bound : ∀ t, ‖x - ∑ i ∈ Finset.range (D*(t+1)), f i‖ ≤ tol (t+1)) :
    Rep (cut D u) x := by
  intro t
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑ i ∈ Finset.range (D*(t+1)), f i) _).trans
  rw [norm_sub_rev _ x]
  apply (add_le_add (total_ok (fun i _ => terms i) (t+1)) (bound t)).trans
  rw [half]
  linarith

theorem solution_cut (α : K) (ha : InDisc α) (f : Lattice.FiniteSolutions) :
    ∃ D : ℕ, ∀ t : ℕ, ‖Lattice.evaluation α f -
      ∑ i ∈ Finset.range (D*(t+1)), term f.val (embed α) i‖ ≤ tol (t+1) := by
  obtain ⟨S,h⟩ := f.property
  obtain ⟨r,lt,hr⟩ := exists_between ha.2
  have rp := (norm_nonneg _).trans_lt lt
  have he : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  let g := fun j => ‖term f.val (r:ℂ) j‖
  have sg : Summable g := converges h _ (he.trans_lt hr)
  have st := (converges h _ ha.2).of_norm
  let a := ‖embed α‖ / r
  have an : 0 ≤ a := div_nonneg (norm_nonneg _) rp.le
  have al : a < 1 := (div_lt_one rp).mpr lt
  obtain ⟨D,e⟩ := slope an al (∑' j, g j)
  refine ⟨D,fun t => ?_⟩
  let L := D*(t+1)
  let v := fun j => g j*a^L
  have sv : Summable v := sg.mul_right _
  have sub : Summable fun j : ℕ => v (j+L) := by
    exact sv.comp_injective (i := fun j => j+L) (fun _ _ h => Nat.add_right_cancel h)
  have bd (j : ℕ) : ‖term f.val (embed α) (j+L)‖ ≤ v (j+L) := by
    have eq : ‖term f.val (embed α) (j+L)‖ = g (j+L)*a^(j+L) := by
      unfold g a term
      rw [norm_mul,norm_mul,norm_pow,norm_pow,he,mul_assoc,← mul_pow,mul_div_cancel₀ _ rp.ne']
    rw [eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one an al.le (Nat.le_add_left _ _))
      (norm_nonneg _)
  have hs := sub.of_nonneg_of_le (fun j => norm_nonneg _) bd
  unfold Lattice.evaluation
  rw [← st.sum_add_tsum_nat_add L,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum bd sub).trans
    (le_trans ?_ (e t)))
  rw [← sg.tsum_mul_right,← sv.sum_add_tsum_nat_add L]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) (pow_nonneg an _))

def inverse (c : G) (D : ℕ) (a : Name) : Name :=
  cut D (fun i => mul (const (times (rat (-1)) c)) (power (add one (mul (const c) a)) i))

lemma inverse_ok {x : ℂ} (nz : x ≠ 0) : ∃ c D, ∀ a, Rep a x → Rep (inverse c D a) x⁻¹ := by
  obtain ⟨c,hc⟩ := perturb _ nz
  let y := 1 + val c * x
  obtain ⟨D,b⟩ := slope (norm_nonneg y) (hc.trans (by norm_num)) ‖x⁻¹‖
  refine ⟨c,D,fun a ha => cut_ok (f := fun i => (-val c)*y^i) ?_ ?_⟩
  · intro i
    have h : Rep (const (times (rat (-1)) c)) (-val c) := by
      simpa using literal (times (rat (-1)) c)
    exact h.mul_ok ((one_ok.add_ok ((literal c).mul_ok ha)).power_ok i)
  · intro t
    let L := D*(t+1)
    have h : x⁻¹ - ∑ i ∈ Finset.range L, (-val c)*y^i = x⁻¹*y^L := by
      rw [← Finset.mul_sum]
      apply mul_left_cancel₀ nz
      rw [mul_sub,← mul_assoc,← mul_assoc,mul_inv_cancel₀ nz,one_mul]
      have g := mul_geom_sum y L
      rw [show x*(-val c) = -(y-1) by unfold y; ring,neg_mul,g]
      ring
    rw [h,norm_mul,norm_pow]
    exact b t
end Cert
