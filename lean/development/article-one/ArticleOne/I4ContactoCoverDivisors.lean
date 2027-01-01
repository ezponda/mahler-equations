import ArticleOne.I4ContactoDirections
open ArticleI ArticleI.Manuscript Real Filter Topology Finset
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {S : Alphabet} {ι : Type} [Fintype ι] {r : ℝ}

lemma linearLarge {c : ℝ} (p : 0 < c) (A : ℝ) :
    ∀ᶠ m : ℕ in atTop, A ≤ c*m := by
  obtain ⟨n,h⟩ := exists_nat_gt (A/c)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [mul_comm,← div_le_iff₀ p]
  exact h.le.trans (by exact_mod_cast hm)

lemma logSmall {c : ℝ} (p : 0 < c) (k : ℕ) :
    ∀ᶠ m : ℕ in atTop, k*log m ≤ c*m := by
  have t : Tendsto (fun m : ℕ => c*m) atTop atTop := tendsto_atTop.2 (linearLarge p)
  filter_upwards [((tendsto_exp_div_pow_atTop k).comp t).eventually
    (eventually_ge_atTop ((c^k)⁻¹)),eventually_gt_atTop 0] with m h hm
  change (c^k)⁻¹ ≤ exp (c*m)/(c*m)^k at h
  rw [le_div_iff₀ (by positivity),mul_pow,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul] at h
  rwa [← log_pow,log_le_iff_le_exp (by positivity)]

def powers (b : S → ℝ) (r : ℝ) (M : ℕ) : Expn S :=
  Finsupp.equivFunOnFinite.symm (fun p => ⌊r^2*b p*M/log (p.val:ℝ)⌋₊)

lemma primeLog (hs : PrimeSet S) (p : S) : 0 < log (p.val:ℝ) :=
  log_pos (by exact_mod_cast (hs _ p.property).one_lt)

lemma divides (hs : PrimeSet S) {a : Expn S} {b : S → ℝ} {M : ℕ}
    (pr : 0 < r) (pb : ∀ p, 0 ≤ b p) (pm : 0 < M) (l : r*M ≤ log (index S a))
    (h : ∀ p, r*b p ≤ direction a p) : index S (powers b r M) ∣ index S a := by
  apply prod_dvd_prod_of_dvd
  intro p _
  apply Nat.pow_dvd_pow
  change ⌊r^2*b p*M/log (p.val:ℝ)⌋₊ ≤ a p
  have lp := primeLog hs p
  have bp := pb p
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ lp]
  have u := (le_div_iff₀ (lt_of_lt_of_le (by positivity) l)).mp (h p)
  nlinarith only [u,mul_le_mul_of_nonneg_left l (mul_nonneg pr.le bp)]

theorem divisors (hs : PrimeSet S) {allow : ℕ → Prop} {b : ι → S → ℝ}
    (cover : LimitCover allow b) (pb : ∀ i p, 0 ≤ b i p) (pr : 0 < r) (lt : r < 1) :
    ∀ᶠ M : ℕ in atTop, ∀ a : Expn S, allow (index S a) →
      level M ≤ index S a*M^(Fintype.card S+2) → ∃ i, index S (powers (b i) r M) ∣ index S a := by
  obtain ⟨N,hn⟩ := eventuallyCovered hs cover pb lt
  filter_upwards [linearLarge pr (log N),logSmall (sub_pos.mpr lt) (Fintype.card S+2),
    eventually_gt_atTop 0] with M big small pm
  intro a ok low
  have p := indexPos hs a
  have l := (levelBounds M).2.2.1.trans (log_le_log
    (by exact_mod_cast (levelBounds M).1) (Nat.cast_le.mpr low))
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow] at l
  have h : r*M ≤ log (index S a) := by linarith
  have n : N ≤ index S a := by
    by_cases z : N=0
    · omega
    exact_mod_cast (log_le_log_iff (by positivity : 0 < (N:ℝ)) (by positivity : 0 < (index S a:ℝ))).mp (big.trans h)
  obtain ⟨i,u⟩ := hn a ok n
  exact ⟨i,divides hs pr (pb i) pm h u⟩
