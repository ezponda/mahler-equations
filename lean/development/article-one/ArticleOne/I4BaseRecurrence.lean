import ArticleOne.I4BaseCover
noncomputable section
namespace I4Base.Reduction
open NumberField Finset Real Filter I4Dispersa ArticleI MvPowerSeries
open scoped NumberField Classical
variable {K σ : Type} [Field K] [NumberField K] {a : ℕ} [DecidableEq σ] [Fintype σ]

theorem smaller {x y : σ →₀ ℕ} (h : x ≠ 0) : size y < size (x+y) := by
  have p : 0 < size x := by
    obtain ⟨i,t⟩ := Finsupp.ne_iff.mp h
    exact (Nat.pos_of_ne_zero t).trans_le (single_le_sum (f := fun i => x i)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  simp [size,sum_add_distrib] at p ⊢
  exact p

theorem recurrence (Q N : MvPolynomial σ (Away K a)) (q : Q.coeff 0 = 0)
    (F : MvPowerSeries σ (Away K a)) (e : F = N + (Q : MvPowerSeries σ (Away K a))*F)
    {u : ℕ} {L C : ℝ} (lp : 1 ≤ L) (cp : (a:ℝ)^u ≤ C)
    (big : L+Q.support.card*L ≤ C)
    (hQ : ∀ t ∈ Q.support, Cover ((a:Away K a)^u*Q.coeff t) L)
    (hN : ∀ t, Cover ((a:Away K a)^u*N.coeff t) L)
    (n : ℕ) (t : σ →₀ ℕ) (ht : size t < n) :
    Cover (((a:Away K a)^u)^n * coeff t F) (C^n) := by
  have l := zero_le_one.trans lp
  have c := le_trans (by positivity : 0 ≤ (a:ℝ)^u) cp
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    let U := (a:Away K a)^u
    let T := (HasAntidiagonal.antidiagonal t).filter fun z => z.1 ∈ Q.support
    have card : T.card ≤ Q.support.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro z hz; exact (mem_filter.mp hz).2
      · intro z hz v hv f
        have g := HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hz).1
        have b := HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp hv).1
        exact Prod.ext f (add_left_cancel (by rw [← f] at b; exact g.trans b.symm))
    have step : coeff t F = N.coeff t + ∑ z ∈ T, Q.coeff z.1 * coeff z.2 F := by
      have r := congrArg (coeff t) e
      rw [map_add,MvPolynomial.coeff_coe,coeff_mul] at r
      simp_rw [MvPolynomial.coeff_coe] at r
      rw [r]
      congr 1
      exact (sum_subset (filter_subset _ _) (fun z hz no => by
        have w : z.1 ∉ Q.support := fun b => no (mem_filter.mpr ⟨hz,b⟩)
        rw [not_ne_iff.mp (mt MvPolynomial.mem_support_iff.mpr w),zero_mul])).symm
    rw [step,mul_add,mul_sum]
    have first : Cover (U^(n+1)*N.coeff t) (L*C^n) := by
      have v := (hN t).mul (coverPow (K := K) (a := a) u n)
      convert v.mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cp n) l) using 1
      unfold U; ring
    have rest (z) (hz : z ∈ T) : Cover (U^(n+1)*(Q.coeff z.1*coeff z.2 F)) (L*C^n) := by
      obtain ⟨w,b⟩ := mem_filter.mp hz
      have ne : z.1 ≠ 0 := by
        intro f
        exact MvPolynomial.mem_support_iff.mp b (by rw [f,q])
      have v := smaller (y := z.2) ne
      rw [HasAntidiagonal.mem_antidiagonal.mp w] at v
      convert (hQ _ b).mul (ih z.2 (by omega)) using 1
      unfold U; ring
    apply (first.add (coverSum T _ rest)).mono
    rw [pow_succ']
    calc
      _ = (L+T.card*L)*C^n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) l)).trans big) (by positivity)
end I4Base.Reduction
