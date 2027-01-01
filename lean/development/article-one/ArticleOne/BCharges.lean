import ArticleOne.BJensen
noncomputable section
namespace I6B
open ArticleI Metric Real
open scoped Classical
variable {α r : K} {m n : ℕ} {δ : ℝ}

def radiusCost (α : K) := -Real.log ‖embed α‖
def preimages (α : K) (m : ℕ) := (Polynomial.nthRootsFinset m α).image embed

theorem cost_pos (ha : InDisc α) : 0 < radiusCost α :=
  neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr ((map_ne_zero_iff embed embed.injective).mpr ha.1)) ha.2)

theorem charge_eq (ha : InDisc α) (hr : r^m = α) (hm : 0 < m) :
    (m : ℝ)*charge (Real.exp (-δ)) (embed r) = radiusCost α - m*δ := by
  have nz : 0 < ‖embed r‖ := norm_pos_iff.mpr ((map_ne_zero_iff embed embed.injective).mpr
    (root_disc hm ha hr).1)
  have E : Real.log ‖embed α‖ = m*Real.log ‖embed r‖ := by
    rw [← hr,map_pow,norm_pow,Real.log_pow]
  rw [charge,zero_sub,norm_neg,Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero nz.ne'),
    Real.log_exp,Real.log_inv,radiusCost,E]
  ring

theorem preimage_sum (ha : InDisc α) (hm : 0 < m) :
    ∑ z ∈ preimages α m, charge (Real.exp (-δ)) z = radiusCost α - m*δ := by
  rw [preimages,Finset.sum_image (embed.injective.injOn)]
  have E (r : K) (hr : r ∈ Polynomial.nthRootsFinset m α) :
      charge (Real.exp (-δ)) (embed r) = (radiusCost α - m*δ)/m :=
    (eq_div_iff (by positivity : (m : ℝ) ≠ 0)).mpr
      (by rw [mul_comm]; exact charge_eq ha ((Polynomial.mem_nthRootsFinset hm α).mp hr) hm)
  rw [Finset.sum_congr rfl E,Finset.sum_const,roots_card hm ha.1,nsmul_eq_mul]
  field_simp

theorem preimage_disjoint (ha : InDisc α) (hm : 0 < m) (hn : 0 < n) (ne : m ≠ n) :
    Disjoint (preimages α m) (preimages α n) := by
  rw [Finset.disjoint_left]
  intro z a b
  obtain ⟨r,p,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨s,q,e⟩ := Finset.mem_image.mp b
  obtain rfl := embed.injective e
  have P := (Polynomial.mem_nthRootsFinset hm α).mp p
  have Q := (Polynomial.mem_nthRootsFinset hn α).mp q
  have H := root_disc hm ha P
  have eq := congrArg (fun x => ‖embed x‖) (P.trans Q.symm)
  simp only [map_pow,norm_pow] at eq
  exact ne ((pow_right_strictAnti₀ (norm_pos_iff.mpr
    ((map_ne_zero_iff embed embed.injective).mpr H.1)) H.2).injective eq)

theorem preimage_inside (ha : InDisc α) (hm : 0 < m) (h : m*δ ≤ radiusCost α)
    {z : ℂ} (hz : z ∈ preimages α m) : z ∈ closedBall (0 : ℂ) |Real.exp (-δ)| := by
  obtain ⟨r,p,rfl⟩ := Finset.mem_image.mp hz
  have P := (Polynomial.mem_nthRootsFinset hm α).mp p
  have E := charge_eq (δ := δ) ha P hm
  have nz := norm_pos_iff.mpr ((map_ne_zero_iff embed embed.injective).mpr (root_disc hm ha P).1)
  rw [charge,zero_sub,norm_neg,Real.log_mul (Real.exp_pos _).ne' (inv_ne_zero nz.ne'),
    Real.log_exp,Real.log_inv] at E
  rw [mem_closedBall,dist_zero_right,abs_of_pos (Real.exp_pos _),← Real.log_le_iff_le_exp nz]
  have mp : (0 : ℝ) < m := by positivity
  nlinarith

theorem root_lower (ha : InDisc α) (s : Finset ℕ) (pos : ∀ m ∈ s, 0 < m)
    (bound : ∀ m ∈ s, m*δ ≤ radiusCost α / 2)
    (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (closedBall 0 |Real.exp (-δ)|))
    (nz : 1 ≤ ‖f 0‖) (zero : ∀ m ∈ s, ∀ r : K, r^m = α → f (embed r) = 0) :
    (s.card : ℝ)*(radiusCost α / 2) ≤
      circleAverage (fun z => Real.log ‖f z‖) 0 (Real.exp (-δ)) := by
  let Z := s.biUnion (preimages α)
  have inside (z : ℂ) (hz : z ∈ Z) : z ∈ closedBall (0 : ℂ) |Real.exp (-δ)| := by
    obtain ⟨m,h,p⟩ := Finset.mem_biUnion.mp hz
    exact preimage_inside ha (pos m h) ((bound m h).trans (by linarith [cost_pos ha])) p
  have E (z : ℂ) (hz : z ∈ Z) : f z = 0 := by
    obtain ⟨m,h,p⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨r,q,rfl⟩ := Finset.mem_image.mp p
    exact zero m h r ((Polynomial.mem_nthRootsFinset (pos m h) α).mp q)
  apply le_trans _ (jensen_lower (Real.exp_pos _) hf nz Z inside E)
  unfold Z
  rw [Finset.sum_biUnion (fun m h n k ne => preimage_disjoint ha (pos m h) (pos n k) ne),
    ← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro m h
  rw [preimage_sum ha (pos m h)]
  linarith [bound m h]
end I6B
