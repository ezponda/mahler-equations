import ArticleOne.I4ContactoLayers
open ArticleI Finset Real
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet}
theorem layerMass (hs : PrimeSet S) (x : S) (u : Expn S) (r A C : ℝ)
    (pr : 0 < r) (pa : 0 ≤ A) (pc : 0 ≤ C) (px : 0 < u x) :
    ∃ B : ℕ, ∀ n (s : Finset (Expn S)), (∀ b ∈ s, Located hs x u r A C n b) →
      ((∑ b ∈ s, index S b):ℝ) ≤ B * exp r ^ n := by
  obtain ⟨M,box⟩ := layerBox hs x u r A C pr pa pc
  let d := Fintype.card S
  let f := fun l : ℕ => (l:ℝ)^d * exp (-1*(l:ℝ))
  have sm : Summable f := summable_pow_mul_exp_neg_nat_mul d (show (0:ℝ)<1 by norm_num)
  let K := ((2*M+1:ℕ):ℝ)^d * exp (C+1)
  have pk : 0 ≤ K := by unfold K; positivity
  refine ⟨⌈K * ∑' l, f l⌉₊,?_⟩
  intro n s loc
  let g := layer S r C n
  let T := s.image g
  rw [← sum_fiberwise_of_maps_to (t := T) (g := g) (fun b hb => mem_image_of_mem g hb)]
  calc
    _ ≤ ∑ l ∈ T, K*f l*exp r^n := by
      apply sum_le_sum
      intro l hl
      have pl : 0 < l := by
        obtain ⟨b,_,rfl⟩ := mem_image.mp hl
        exact Nat.succ_pos _
      let t := s.filter (fun b => g b = l)
      have card := layerCount x u px n M l pl t (by
        intro b hb j
        obtain ⟨m,e⟩ := mem_filter.mp hb
        rw [← e]
        exact box n b (loc b m) j)
      have bound (b) (hb : b ∈ t) : (index S b:ℝ) ≤ exp (n*r+C+1-l) := by
        obtain ⟨m,e⟩ := mem_filter.mp hb
        have h := (loc b m).top
        change log (index S b)-b x*r ≤ C at h
        have z : (b x:ℝ) ≤ n := by exact_mod_cast (loc b m).low.le
        have p := indexPos hs b
        rw [← log_le_log_iff (by positivity) (by positivity),log_exp,← e]
        unfold g layer
        rw [Nat.cast_add,Nat.cast_one]
        linarith [Nat.floor_le (show 0 ≤ n*r+C-log (index S b) by nlinarith)]
      calc
        _ ≤ ∑ _b ∈ t, exp (n*r+C+1-l) := sum_le_sum bound
        _ ≤ (((2*M+1)*l)^d:ℕ) * exp (n*r+C+1-l) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
        _ = _ := by
          rw [show (n:ℝ)*r+C+1-l = C+1+(-1*l)+n*r by ring,exp_add,exp_add,exp_nat_mul,
            Nat.cast_pow,Nat.cast_mul,mul_pow]
          unfold K f
          ring
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine le_trans (mul_le_mul_of_nonneg_left (sm.sum_le_tsum T ?_) pk) (Nat.le_ceil _)
      intro l _
      unfold f
      positivity
