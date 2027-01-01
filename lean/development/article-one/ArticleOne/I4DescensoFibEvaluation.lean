import ArticleOne.I4DescensoFibDivisors

namespace I4Descenso.Fib
open ArticleI Finset PowerSeries Mesh
open scoped Classical
noncomputable section

variable {S : Alphabet} {I : Type}

theorem orderZeroColumnCoeffs (L : Columns S I) (i : I) (hi : L.f i ≠ 0) (hk : L.order i = 0)
    (u : ℕ → ℤ) (κ : ℕ → ℝ)
    (psi : ∀ s r, ((L.psi i s r : ℚ):ℝ) = (u s:ℝ)*κ r)
    (supp : ∀ s, u s ≠ 0 → 0 < s ∧ s.primeFactors ⊆ S)
    (n : ℕ) : ((coeff n (input L i):ℚ):ℝ) = ∑ s ∈ n.divisors, (u s:ℝ)*κ (n/s) := by
  by_cases nz : n = 0
  · simp [nz,input,Plan.allowed,Finset.filter_singleton]
  let B := (Plan.allowed S n).filter (fun s => s ∣ n)
  have mem (s : ℕ) : s ∈ B ↔ s ∈ n.divisors ∧ s.primeFactors ⊆ S := by
    constructor
    · intro h
      obtain ⟨hl,dvd⟩ := mem_filter.mp h
      exact ⟨Nat.mem_divisors.mpr ⟨dvd,nz⟩,(mem_filter.mp hl).2.2⟩
    · rintro ⟨hn,hs⟩
      have dvd := Nat.dvd_of_mem_divisors hn
      have le := Nat.le_of_dvd (Nat.pos_of_ne_zero nz) dvd
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (by omega),Nat.pos_of_mem_divisors hn,hs⟩,dvd⟩
  rw [input,coeff_mk,Rat.cast_sum]
  have divsum : ∑ s ∈ Plan.allowed S n, ((coeff n (inputSeed L i s):ℚ):ℝ) =
      ∑ s ∈ B, (u s:ℝ) * κ (n/s) := by
    rw [show B = (Plan.allowed S n).filter (fun s => s ∣ n) from rfl,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s hs
    simp only [inputSeed,ite_eq_right hi,periodic,hk,coeff_mk,pow_zero,one_mul]
    by_cases ds : s ∣ n
    · have dn : n/s ≠ 0 := by
        intro h
        have e := Nat.div_mul_cancel ds
        rw [h,zero_mul] at e
        exact nz e.symm
      rw [ite_eq_left ds,ite_eq_right dn,ite_eq_left ds,psi]
    · simp [ds]
  rw [divsum]
  apply Finset.sum_subset (fun s h => ((mem s).mp h).1)
  intro s hn hb
  have zero : u s = 0 := by
    by_contra e
    exact hb ((mem s).mpr ⟨hn,(supp s e).2⟩)
  simp [zero]

theorem orderZeroColumn (L : Columns S I) (i : I) (hi : L.f i ≠ 0) (hk : L.order i = 0)
    (u : ℕ → ℤ) (κ : ℕ → ℝ)
    (psi : ∀ s r, ((L.psi i s r : ℚ):ℝ) = (u s:ℝ)*κ r)
    (supp : ∀ s, u s ≠ 0 → 0 < s ∧ s.primeFactors ⊆ S)
    (ub : ∀ n, |u n| ≤ 1) (kb : ∀ n, ‖κ n‖ ≤ 1)
    {x : ℝ} (pos : 0 ≤ x) (lt : x < 1) :
    valueAt (x:ℂ) (input L i) =
      ((∑' s : ℕ+, (u s.val:ℝ) * (∑' r : ℕ+, κ r.val * (x^s.val)^r.val)) : ℝ) := by
  let a s r := (u s:ℝ)*κ r
  have coeffs := orderZeroColumnCoeffs L i hi hk u κ psi supp
  have b (s r : ℕ) : ‖a s r‖ ≤ 1 := by
    unfold a
    rw [norm_mul,Real.norm_eq_abs,← Int.cast_abs]
    calc
      _ ≤ 1 * ‖κ r‖ := mul_le_mul_of_nonneg_right (by exact_mod_cast ub s) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using kb r
  calc
    valueAt (x:ℂ) (input L i) = ((∑' n : ℕ, (∑ s ∈ n.divisors, a s (n/s))*x^n) : ℝ) := by
      rw [valueAt,Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      rw [Complex.ofReal_mul,Complex.ofReal_pow,← coeffs]
      simp only [termAt,Complex.ofReal_ratCast]
    _ = _ := by
      rw [sumOverDivisors pos lt a b]
      congr 1
      apply tsum_congr
      intro s
      rw [← tsum_mul_left]
      apply tsum_congr
      intro r
      dsimp only [a]
      rw [pow_mul]
      ring

theorem twoSeedValues {P : Finset ℕ} (hP : PrimeSet P) (two : 2 ∈ P) (u v : ℕ → ℤ)
    (support : ∀ n, (u n ≠ 0 ∨ v n ≠ 0) → n ∈ mono P)
    (bounded : ∀ n, |u n| ≤ 1 ∧ |v n| ≤ 1) :
    ∃ A : Data (insert 3 P) Bool,
      Function.Injective A.kind ∧ (∃ p, A.WeightBound p) ∧
      (((Function.support u).Infinite ∨ (Function.support v).Infinite) →
        ∃ i, (Scalar.supportedWeights A i).Infinite) ∧
      ∀ x : ℝ, 0 ≤ x → x < 1 →
        (∑ i, valueAt (x:ℂ) (input A.columns i)) =
          (((∑' n, (u n:ℝ)*(x^n/(1+(x^n)^2))) +
            ∑' n, (v n:ℝ)*(x^n/(1-x^n))) : ℝ) := by
  obtain ⟨A,inj,grow,inf,read⟩ := twoSeedData P hP two u v support bounded
  refine ⟨A,inj,grow,inf,?_⟩
  have supp (a : ℕ → ℤ) (inc : ∀ n, a n ≠ 0 → u n ≠ 0 ∨ v n ≠ 0) (n : ℕ) (nz : a n ≠ 0) :
      0 < n ∧ n.primeFactors ⊆ insert 3 P := by
    obtain ⟨hp,sm⟩ := monoSmooth hP (support n (inc n nz))
    exact ⟨hp,fun z hz => mem_insert_of_mem (sm hz)⟩
  have zero (a : ℕ → ℤ) (inc : ∀ n, a n ≠ 0 → u n ≠ 0 ∨ v n ≠ 0) : a 0 = 0 := by
    by_contra h
    exact (supp a inc 0 h).1.false
  intro x pos lt
  have psiU (s r : ℕ) : ((A.columns.psi true s r:ℚ):ℝ) = (u s:ℝ)*kernelFour r := by
    rw [(read s r).1]
    unfold kernelFour
    split_ifs <;> push_cast <;> rfl
  have psiV (s r : ℕ) : ((A.columns.psi false s r:ℚ):ℝ) = (v s:ℝ)*(1:ℝ) := by
    rw [(read s r).2.1,Rat.cast_intCast,mul_one]
  have uval := orderZeroColumn A.columns true (by rw [(read 0 0).2.2.1]; decide)
    (read 0 0).2.2.2.2.1 u kernelFour psiU (supp u (fun _ => Or.inl))
    (fun n => (bounded n).1) (by intro n; unfold kernelFour; split_ifs <;> norm_num) pos lt
  have vval := orderZeroColumn A.columns false (by rw [(read 0 0).2.2.2.1]; decide)
    (read 0 0).2.2.2.2.2 v (fun _ => 1) psiV (supp v (fun _ => Or.inr))
    (fun n => (bounded n).2) (fun _ => by simp) pos lt
  have uu : (∑' s : ℕ+, (u s.val:ℝ) * ∑' r : ℕ+, kernelFour r.val * (x ^ s.val)^r.val) =
      ∑' n : ℕ, (u n:ℝ)*(x^n/(1+(x^n)^2)) := by
    calc
      _ = ∑' s : ℕ+, (u s.val:ℝ)* (x^s.val/(1+(x^s.val)^2)) := by
        apply tsum_congr
        intro s
        exact congrArg (fun y : ℝ => (u s.val:ℝ)*y)
          (tsum_kernelFour (x := x^s.val) (pow_nonneg pos _) (pow_lt_one₀ pos lt s.2.ne'))
      _ = _ := tsum_pnat_eq_tsum_of_eq_zero
        (f := fun n : ℕ => (u n:ℝ)*(x^n/(1+(x^n)^2))) (by simp [zero u (fun _ => Or.inl)])
  have vv : (∑' s : ℕ+, (v s.val:ℝ) * ∑' r : ℕ+, (1:ℝ) * (x ^ s.val)^r.val) =
      ∑' n : ℕ, (v n:ℝ)*(x^n/(1-x^n)) := by
    calc
      _ = ∑' s : ℕ+, (v s.val:ℝ)* (x^s.val/(1-x^s.val)) := by
        apply tsum_congr
        intro s
        simp only [one_mul]
        exact congrArg (fun y : ℝ => (v s.val:ℝ)*y)
          (tsum_lambertKernel (x := x^s.val) (pow_nonneg pos _) (pow_lt_one₀ pos lt s.2.ne'))
      _ = _ := tsum_pnat_eq_tsum_of_eq_zero
        (f := fun n : ℕ => (v n:ℝ)*(x^n/(1-x^n))) (by simp [zero v (fun _ => Or.inr)])
  rw [Fintype.sum_bool,uval,vval,uu,vv,Complex.ofReal_add]

end
end I4Descenso.Fib
