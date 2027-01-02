import CandidateI.InfinitePrimes.Selection
import CandidateI.Opening.Ordered
import CandidateI.Opening.Divisors

/-! The two integer counts, their uniform majorant and continuity in the prime set. -/
set_option autoImplicit false
noncomputable section
namespace CandidateI.InfinitePrimes
open _root_.ArticleI CandidateI.Opening Finset Filter
open scoped Classical Topology

/-- The coefficient of `z ^ n` in `G_S` (`false`) and in `T_S` (`true`), for any set `S` of primes: the number of ordered factorizations of `n` into primes of `S`
(`ordered_count`), and the number of divisors of `n` all of whose prime factors are in `S`. In the first, only the primes that divide `n` can occur. -/
def count (b : Bool) (S : Set ℕ) (n : ℕ) : ℕ :=
  if b then (n.divisors.filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S).card
  else Nat.card (Factorizations (n.primeFactors.filter (· ∈ S)) n)

theorem ordered_count {S : Set ℕ} (h : ∀ p ∈ S, Nat.Prime p) (n : ℕ) :
    count false S n = Nat.card {l : List ℕ // (∀ p ∈ l, p ∈ S) ∧ l.prod = n} := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun l => ?_
  constructor
  · exact fun a => ⟨fun p hp => (mem_filter.mp (a.1 p hp)).2,a.2⟩
  rintro ⟨hl,rfl⟩
  have nz : l.prod ≠ 0 := fun e => (h 0 (hl 0 (List.prod_eq_zero_iff.mp e))).ne_zero rfl
  exact ⟨fun p hp => mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨h p (hl p hp),List.dvd_prod hp,nz⟩,hl p hp⟩,rfl⟩

/-- The power series `G_S` (`false`) and `T_S` (`true`). -/
def series (b : Bool) (S : Set ℕ) : Series := PowerSeries.mk fun n => (count b S n : K)

theorem finite_G {S : Finset ℕ} (h : PrimeSet S) :
    series false S = orderedSeries S := by
  ext1 n
  rw [series,orderedSeries,PowerSeries.coeff_mk,PowerSeries.coeff_mk,ordered_count h]
  rfl

theorem series_T (S : Set ℕ) : series true S = divisorSeries S := rfl

private theorem squares (S : Finset ℕ) (h : PrimeSet S) :
    ∑ p ∈ S, (1:ℝ) / (p:ℝ)^2 ≤ 1 := by
  let f (i : ℕ) : ℝ := 1 / ((i:ℝ)+1)
  have step (i : ℕ) : 1 / ((i:ℝ)+2)^2 ≤ f i - f (i+1) := by
    unfold f
    push_cast
    rw [show (i:ℝ)+1+1 = i+2 by ring]
    field_simp
    linarith
  let A := S.image (fun p => p-2)
  have inj : Set.InjOn (fun p : ℕ => p-2) S := by
    intro p hp q hq e
    have := (h p hp).two_le
    have := (h q hq).two_le
    dsimp at e
    omega
  have sub : A ⊆ range (S.sup id + 1) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have hp' : p ≤ S.sup id := le_sup (f := id) hp
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ i ∈ A, 1 / ((i:ℝ)+2)^2 := by
      unfold A
      rw [sum_image inj]
      refine sum_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (h p hp).two_le, Nat.cast_ofNat, sub_add_cancel]
    _ ≤ ∑ i ∈ range (S.sup id + 1), 1 / ((i:ℝ)+2)^2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ ≤ ∑ i ∈ range (S.sup id + 1), (f i - f (i+1)) := sum_le_sum fun i _ => step i
    _ ≤ 1 := by
      rw [sum_range_sub']
      exact sub_le_self _ (by unfold f; positivity) |>.trans (by simp [f])

private theorem ordered_bound {S : Finset ℕ} (h : PrimeSet S) (n : ℕ) :
    (Nat.card (Factorizations S n) : ℝ) ≤ (n:ℝ)^2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases zero : n = 0
    · subst n
      have : IsEmpty (Factorizations S 0) := ⟨fun ⟨l,hl,e⟩ =>
        (h 0 (hl 0 (List.prod_eq_zero_iff.mp e))).ne_zero rfl⟩
      simp [Nat.card_of_isEmpty]
    rw [card_factorizations h]
    by_cases one : n = 1
    · subst n
      have nd (p : S) : ¬ p.val ∣ 1 := fun e => (h _ p.2).ne_one (Nat.eq_one_of_dvd_one e)
      simp [nd]
    rw [ite_eq_right one,zero_add,Nat.cast_sum]
    calc
      _ ≤ ∑ p : S, (1/(p.val:ℝ)^2) * (n:ℝ)^2 := by
        refine sum_le_sum fun p _ => ?_
        split_ifs with d
        · refine (ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (h _ p.2).one_lt)).trans ?_
          rw [Nat.cast_div d (by exact_mod_cast (h _ p.2).ne_zero : (p.val:ℝ) ≠ 0), div_pow]
          exact le_of_eq (by ring)
        · rw [Nat.cast_zero]
          positivity
      _ ≤ (n:ℝ)^2 := by
        rw [← sum_mul, sum_coe_sort S (fun p : ℕ => (1:ℝ)/(p:ℝ)^2)]
        exact mul_le_of_le_one_left (by positivity) (squares S h)

theorem count_bound (b : Bool) (S : Set ℕ) (n : ℕ) : (count b S n : ℝ) ≤ (n:ℝ)^2 := by
  cases b
  · exact ordered_bound (S := n.primeFactors.filter (· ∈ S))
      (fun p hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1) n
  · have le : count true S n ≤ n := (card_filter_le _ (fun d => ∀ p : ℕ, p.Prime → p ∣ d → p ∈ S)).trans (Nat.card_divisors_le_self n)
    exact_mod_cast le.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)

theorem count_local (b : Bool) {S T : Set ℕ} {n : ℕ} (h : ∀ p ≤ n, p ∈ S ↔ p ∈ T) :
    count b S n = count b T n := by
  cases b
  · have eq : n.primeFactors.filter (· ∈ S) = n.primeFactors.filter (· ∈ T) :=
      filter_congr fun p hp => h p (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (Nat.mem_primeFactors.mp hp).2.2) (Nat.mem_primeFactors.mp hp).2.1)
    simp [count,eq]
  · have eq : (n.divisors.filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ S) =
        n.divisors.filter fun d => ∀ p, p.Prime → p ∣ d → p ∈ T := by
      refine filter_congr fun d hd => forall_congr' fun p => imp_congr_right fun _ =>
        imp_congr_right fun pd => ?_
      obtain ⟨dn,nz⟩ := Nat.mem_divisors.mp hd
      exact h p (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (pd.trans dn))
    exact congrArg Finset.card eq

variable {F : Type} [NormedField F] [CompleteSpace F]

/-- The value `G_S(z)` (`false`) or `T_S(z)` (`true`), the sum of the series in `F`. For `‖z‖ < 1` it converges absolutely (`converges`). -/
def value (z : F) (b : Bool) (S : Set ℕ) : F := ∑' n : ℕ, (count b S n : F) * z^n

omit [CompleteSpace F] in
private theorem majorant {z : F} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (n:ℝ)^2 * ‖z‖^n) :=
  summable_pow_mul_geometric_of_norm_lt_one 2 (by simpa using hz : ‖‖z‖‖ < 1)

omit [CompleteSpace F] in
private theorem domination (z : F) (b : Bool) (S : Set ℕ) (n : ℕ) :
    ‖(count b S n : F) * z^n‖ ≤ (n:ℝ)^2 * ‖z‖^n := by
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right ((show ‖(count b S n : F)‖ ≤ (count b S n : ℝ) by simpa using (Nat.norm_cast_le (α := F) (count b S n))).trans (count_bound b S n)) (by positivity)

theorem converges {z : F} (hz : ‖z‖ < 1) (b : Bool) (S : Set ℕ) :
    HasSum (fun n : ℕ => (count b S n : F) * z^n) (value z b S) ∧
    Summable (fun n : ℕ => ‖(count b S n : F) * z^n‖) := by
  have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (domination z b S) (majorant hz)
  exact ⟨h.of_norm.hasSum,h⟩

omit [CompleteSpace F] in
theorem value_eq {φ : K →+* F} {z y : F} {b : Bool} {S : Set ℕ}
    (h : I4Contacto.Absolute φ z (series b S) y) : value z b S = y := by
  simpa only [I4Contacto.placeTerm, series, PowerSeries.coeff_mk, map_natCast, value] using h.1.tsum_eq

theorem continuous_value {z : F} (hz : ‖z‖ < 1) (b : Bool) (S : Set ℕ)
    (A : ℕ → Set ℕ) (agree : ∀ y p, p ≤ y → (p ∈ A y ↔ p ∈ S)) :
    Tendsto (fun y => value z b (A y)) atTop (𝓝 (value z b S)) := by
  refine tendsto_tsum_of_dominated_convergence (f := fun y n => (count b (A y) n : F) * z^n)
    (g := fun n => (count b S n : F) * z^n) (majorant hz) (fun n => ?_)
    (Eventually.of_forall fun y => domination z b (A y))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop n] with y hy
  rw [count_local b (S := A y) (T := S) (n := n) (fun p hp => agree y p (hp.trans hy))]

end CandidateI.InfinitePrimes
