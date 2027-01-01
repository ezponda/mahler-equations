import ArticleOne.I4BaseFiber
noncomputable section
namespace I4Base.Moduli
open ArticleI Finset Real
open scoped Classical
def step (k i : ℕ) := 6*k*i+1
def progression (k N : ℕ) := (Icc 1 N).image (step k)
theorem stepFacts {k N x : ℕ} (h : x ∈ progression k N) :
    (0 < x ∧ x ≤ (6*k+1)*N) ∧ ∀ p : ℕ, p.Prime → p ∣ x → Legal k p := by
  obtain ⟨i,t,rfl⟩ := mem_image.mp h
  obtain ⟨a,b⟩ := mem_Icc.mp t
  constructor
  · unfold step
    rw [add_mul,one_mul]
    exact ⟨by omega,Nat.add_le_add (Nat.mul_le_mul_left _ b) (a.trans b)⟩
  intro p pr d
  have nd : ¬ p ∣ 6*k*i := fun e => pr.not_dvd_one ((Nat.dvd_add_right e).mp d)
  have f : ¬ p ∣ 6 := fun e => nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
  have l := pr.two_le
  refine ⟨pr,?_,fun e => nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right e _) _)⟩
  by_contra! r
  interval_cases p <;> norm_num at f

theorem gainLower {k N z : ℕ} (kp : 0 < k) (sz : ((6*k+1)*N)^2 ≤ z) :
    (log ↑(N+1) / (6*(k:ℝ)+1))^2 ≤ gain k z := by
  let L := (6*k+1)*N
  let P := progression k N
  let T := P ×ˢ P
  have maps (u) (t : u ∈ T) : supp u ∈ family k z := by
    obtain ⟨a,b⟩ := mem_product.mp t
    obtain ⟨c,d⟩ := stepFacts a
    obtain ⟨e,f⟩ := stepFacts b
    have m := (Nat.mul_le_mul c.2 e.2).trans ((sq L).symm.le.trans sz)
    have pos := Nat.mul_pos c.1 e.1
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,(Nat.le_of_dvd pos
      (Nat.prod_primeFactors_dvd _)).trans m⟩
    intro p hp
    obtain ⟨pr,hp,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd pos hp).trans m,pr⟩,
      (pr.dvd_mul.mp hp).elim (d p pr) (f p pr)⟩
  have lower : log ↑(N+1) / (6*(k:ℝ)+1) ≤ ∑ i ∈ P, (i:ℝ)⁻¹ := by
    have inj : Function.Injective (step k) := fun i j h =>
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 6*k) (Nat.add_right_cancel h)
    apply le_trans (div_le_div_of_nonneg_right (log_add_one_le_harmonic N) (by positivity))
    unfold P progression
    rw [sum_image inj.injOn,harmonic_eq_sum_Icc]
    push_cast
    rw [sum_div]
    apply sum_le_sum
    intro i hi
    have h := (mem_Icc.mp hi).1
    rw [div_eq_mul_inv,← mul_inv]
    apply inv_anti₀ (by unfold step; positivity)
    unfold step
    push_cast
    nlinarith [show (1:ℝ) ≤ i by exact_mod_cast h]
  apply le_trans (pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by simp)) (by positivity)) lower 2)
  rw [sq,sum_mul_sum]
  change (∑ i ∈ P, ∑ j ∈ P, price (i,j)) ≤ _
  rw [← sum_product P P price,← sum_fiberwise_of_maps_to maps]
  apply sum_le_sum
  intro A a
  apply fiber (L := L) (leg a)
  intro u t
  obtain ⟨b,e⟩ := mem_filter.mp t
  exact ⟨(stepFacts (mem_product.mp b).1).1,(stepFacts (mem_product.mp b).2).1,e⟩
end I4Base.Moduli
