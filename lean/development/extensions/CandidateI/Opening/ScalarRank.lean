import MahlerEquations.ArticleI.ExternalInputs
import CandidateI.Opening.LambertRank
import CandidateI.DescentMeasure

/-!
# Linear rank of the scalar sums at the reciprocal of an integer: several types

Article I, Section 13, remark after Theorem 13.4 (`scalarcells`), for lists of sums `∑_i ∑_{s ∈ M_S} c_i(s) Θ_i(z^s)` at `z = 1/b`,
with one column for each type `Θ_i`.

* `rational_periodic`: `∑ t^k ψ(t) y^t` is rational for rational `y`, `|y| < 1`, and a periodic rational `ψ`.
* `finite_rational`: finitely supported weights give a rational value.
* `mix_bound`: the bounds of the theorem pass to rational combinations.
* `scalar_linear_rank`: the dimension is one plus the rank of the weight vectors modulo finitely supported vectors.

The last one uses input (a), through Theorem 13.4. The case of the displayed Lambert sums is in `CandidateI.Opening.LambertRank`.
-/

set_option autoImplicit false

open ArticleI I4Descenso I4Descenso.Mesh I4Descenso.Lambert Finset
open I4Descenso.Plan (allowed)
open PowerSeries (coeff coeff_mk coeff_monomial)
open scoped Classical

noncomputable section
namespace CandidateI.Opening

/-! ## Rational values -/

theorem rational_periodic {g : ℕ} (hg : 0 < g) {ψ : ℕ → ℚ} (per : ∀ t, ψ (t + g) = ψ t) {y : ℚ}
    (hy : ‖(y : ℂ)‖ < 1) (k : ℕ) :
    ∃ q : ℚ, HasSum (fun t : ℕ => (((t : ℚ) ^ k * ψ t : ℚ) : ℂ) * (y : ℂ) ^ t) q := by
  let f (k t : ℕ) : ℂ := (((t : ℚ) ^ k * ψ t : ℚ) : ℂ) * (y : ℂ) ^ t
  have mod (t : ℕ) : ψ (t % g) = ψ t := (show Function.Periodic ψ g from per).map_mod_nat t
  have bound (t : ℕ) : ‖(ψ t : ℂ)‖ ≤ ∑ r ∈ range g, ‖(ψ r : ℂ)‖ := by
    rw [← mod t]
    exact single_le_sum (f := fun r => ‖(ψ r : ℂ)‖) (fun _ _ => norm_nonneg _) (mem_range.mpr (Nat.mod_lt t hg))
  have sm (k : ℕ) : Summable (f k) := by
    have h := ((summable_pow_mul_geometric_of_norm_lt_one k hy).norm).mul_left (∑ r ∈ range g, ‖(ψ r : ℂ)‖)
    refine Summable.of_norm_bounded h fun t => ?_
    have e : f k t = (ψ t : ℂ) * ((t : ℂ) ^ k * (y : ℂ) ^ t) := by
      simp only [f]
      push_cast
      ring
    rw [e, norm_mul]
    exact mul_le_mul_of_nonneg_right (bound t) (norm_nonneg _)
  have yg : (1 : ℂ) - (y : ℂ) ^ g ≠ 0 := by
    intro h
    have : ‖(y : ℂ) ^ g‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hy hg.ne'
    rw [← sub_eq_zero.mp h, norm_one] at this
    exact lt_irrefl _ this
  have shift (k t : ℕ) : f k (t + g) =
      ∑ i ∈ range (k + 1), ((y : ℂ) ^ g * ((g : ℂ) ^ (k - i) * (k.choose i : ℂ))) * f i t := by
    simp only [f, per]
    push_cast
    rw [add_pow, pow_add, sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  have main (k : ℕ) : ∃ q : ℚ, ∑' t, f k t = q := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      choose! q hq using ih
      have split := (sm k).sum_add_tsum_nat_add g
      have tail : ∑' t, f k (t + g) = (y : ℂ) ^ g * ∑' t, f k t +
          ∑ i ∈ range k, ((y : ℂ) ^ g * ((g : ℂ) ^ (k - i) * (k.choose i : ℂ))) * q i := by
        rw [tsum_congr (shift k), Summable.tsum_finsetSum fun i _ => (sm i).mul_left _, sum_range_succ, add_comm]
        congr 1
        · rw [tsum_mul_left, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
        · exact sum_congr rfl fun i hi => by rw [tsum_mul_left, hq i (mem_range.mp hi)]
      refine ⟨(∑ t ∈ range g, (t : ℚ) ^ k * ψ t * y ^ t +
        ∑ i ∈ range k, (y ^ g * ((g : ℚ) ^ (k - i) * (k.choose i : ℚ))) * q i) / (1 - y ^ g), ?_⟩
      have head : ∑ t ∈ range g, f k t = ((∑ t ∈ range g, (t : ℚ) ^ k * ψ t * y ^ t : ℚ) : ℂ) := by
        rw [Rat.cast_sum]
        exact sum_congr rfl fun t _ => by simp only [f]; push_cast; ring
      have rest : ∑ i ∈ range k, ((y : ℂ) ^ g * ((g : ℂ) ^ (k - i) * (k.choose i : ℂ))) * q i =
          ((∑ i ∈ range k, (y ^ g * ((g : ℚ) ^ (k - i) * (k.choose i : ℚ))) * q i : ℚ) : ℂ) := by
        push_cast
        rfl
      rw [Rat.cast_div, Rat.cast_add, ← head, ← rest, Rat.cast_sub, Rat.cast_one, Rat.cast_pow, eq_div_iff yg]
      linear_combination -split + tail
  obtain ⟨q, hq⟩ := main k
  exact ⟨q, hq ▸ (sm k).hasSum⟩

/-! ## The sums -/

section Sums
variable {S : Alphabet} {I : Type}

/-- The data of a list entry: the types `Θ_i` are fixed, the weights are `w`. -/
def withWeights (kind : I → Option BasisSeed) (sup : ∀ r, ((kind r).elim 0 BasisSeed.g).primeFactors ⊆ S)
    (w : I → ℕ → ℚ) : Data S I := ⟨kind, w, sup⟩

variable (kind : I → Option BasisSeed) (sup : ∀ r, ((kind r).elim 0 BasisSeed.g).primeFactors ⊆ S)

/-- The coefficient of `z^n` in `Θ_i(z^s)`. -/
def unitCoeff (i : I) (s n : ℕ) : ℚ := coeff n (inputSeed (withWeights kind sup fun _ _ => 1).columns i s)

theorem coeff_seed (w : I → ℕ → ℚ) (i : I) (s n : ℕ) :
    coeff n (inputSeed (withWeights kind sup w).columns i s) = w i s * unitCoeff kind sup i s n := by
  by_cases h : (kind i).elim 0 BasisSeed.g = 0
  · have a (v : I → ℕ → ℚ) : inputSeed (withWeights kind sup v).columns i s =
        PowerSeries.monomial s (v i s * (kind i).elim 1 fun a => a.entry ((1 : ℕ) : ZMod a.g)) := ite_eq_left h
    rw [unitCoeff, a, a, coeff_monomial, coeff_monomial]
    split_ifs <;> ring
  · have a (v : I → ℕ → ℚ) : inputSeed (withWeights kind sup v).columns i s =
        periodic s ((kind i).elim 0 BasisSeed.k) fun t => v i s * (kind i).elim 1 fun a => a.entry (t : ZMod a.g) :=
      ite_eq_right h
    rw [unitCoeff, a, a, periodic, periodic, coeff_mk, coeff_mk]
    split_ifs <;> ring

theorem coeff_input (w : I → ℕ → ℚ) (i : I) (n : ℕ) :
    coeff n (input (withWeights kind sup w).columns i) = ∑ s ∈ allowed S n, w i s * unitCoeff kind sup i s n := by
  rw [input, coeff_mk]
  exact sum_congr rfl fun s _ => coeff_seed kind sup w i s n

theorem unitCoeff_support {i : I} {s n : ℕ} (h : unitCoeff kind sup i s n ≠ 0) : s ∣ n ∧ (0 < s → s ≤ n) := by
  unfold unitCoeff inputSeed at h
  split_ifs at h with f0
  · rw [coeff_monomial] at h
    split_ifs at h with e
    · exact ⟨e ▸ dvd_refl _, fun _ => e.ge⟩
    · exact absurd rfl h
  · obtain ⟨d, n0⟩ := periodicSupport h
    exact ⟨d, fun _ => Nat.le_of_dvd (Nat.pos_of_ne_zero n0) d⟩

/-- The value of `Θ_i(z^s)` at a rational point of the disc is rational. -/
theorem unit_rational {y : ℚ} (hy : ‖(y : ℂ)‖ < 1) (i : I) {s : ℕ} (hs : 0 < s) :
    ∃ q : ℚ, HasSum (fun n => (unitCoeff kind sup i s n : ℂ) * (y : ℂ) ^ n) q := by
  let L := (withWeights kind sup fun _ _ => 1).columns
  by_cases f0 : L.f i = 0
  · have e (n : ℕ) : unitCoeff kind sup i s n = if n = s then L.psi i s 1 else 0 := by
      unfold unitCoeff inputSeed
      rw [ite_eq_left f0, coeff_monomial]
    refine ⟨L.psi i s 1 * y ^ s, ?_⟩
    convert hasSum_single s fun n (ne : n ≠ s) => ?_ using 1
    · rw [e, ite_eq_left rfl]
      push_cast
      rfl
    · rw [e, ite_eq_right ne, Rat.cast_zero, zero_mul]
  · have e (t : ℕ) : unitCoeff kind sup i s (s * t) =
        (t : ℚ) ^ L.order i * (if t = 0 then 0 else L.psi i s t) := by
      unfold unitCoeff inputSeed
      rw [ite_eq_right f0, periodic, coeff_mk, ite_eq_left (dvd_mul_right s t), Nat.mul_div_cancel_left t hs]
    have ys : ‖((y ^ s : ℚ) : ℂ)‖ < 1 := by
      rw [Rat.cast_pow, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hy hs.ne'
    obtain ⟨q, hq⟩ := rational_periodic (Nat.pos_of_ne_zero f0) (fun t => L.per i s t) ys (L.order i)
    have single : HasSum (fun t : ℕ => if t = 0 then (((0 : ℚ) ^ L.order i * L.psi i s 0 : ℚ) : ℂ) else 0)
        ((0 : ℚ) ^ L.order i * L.psi i s 0 : ℚ) := by
      convert hasSum_single 0 fun t (ne : t ≠ 0) => ?_ using 1
      · rw [ite_eq_left rfl]
      · rw [ite_eq_right ne]
    refine ⟨q - (0 : ℚ) ^ L.order i * L.psi i s 0, ?_⟩
    have inj : Function.Injective fun t : ℕ => s * t := fun _ _ h => Nat.eq_of_mul_eq_mul_left hs h
    refine (inj.hasSum_iff fun n hn => ?_).mp ?_
    · by_contra h
      have nz : unitCoeff kind sup i s n ≠ 0 := fun z => h (by rw [z, Rat.cast_zero, zero_mul])
      obtain ⟨t, rfl⟩ := (unitCoeff_support kind sup nz).1
      exact hn ⟨t, rfl⟩
    · rw [Rat.cast_sub]
      refine (hq.sub single).congr_fun fun t => ?_
      simp only [Function.comp_apply]
      rw [e]
      by_cases t0 : t = 0
      · subst t0
        simp
      · rw [ite_eq_right t0, ite_eq_right t0, sub_zero, Rat.cast_pow, ← pow_mul]

/-- "A finitely supported vector gives a rational value." -/
theorem finite_rational {y : ℚ} (hy : ‖(y : ℂ)‖ < 1) (w : I → ℕ → ℚ) (i : I)
    (fin : (Scalar.supportedWeights (withWeights kind sup w) i).Finite) :
    ∃ q : ℚ, valueAt (y : ℂ) (input (withWeights kind sup w).columns i) = q := by
  choose! q hq using fun s (hs : 0 < s) => unit_rational kind sup hy i hs
  let F := fin.toFinset
  have mem (s : ℕ) : s ∈ F ↔ 0 < s ∧ s.primeFactors ⊆ S ∧ w i s ≠ 0 := fin.mem_toFinset
  have total : HasSum (fun n => ∑ s ∈ F, (w i s : ℂ) * ((unitCoeff kind sup i s n : ℂ) * (y : ℂ) ^ n))
      (∑ s ∈ F, (w i s : ℂ) * q s) :=
    hasSum_sum fun s hs => (hq s ((mem s).mp hs).1).mul_left _
  refine ⟨∑ s ∈ F, w i s * q s, ?_⟩
  have e (n : ℕ) : termAt (y : ℂ) (input (withWeights kind sup w).columns i) n =
      ∑ s ∈ F, (w i s : ℂ) * ((unitCoeff kind sup i s n : ℂ) * (y : ℂ) ^ n) := by
    rw [termAt, coeff_input, Rat.cast_sum, sum_mul]
    have swap : ∑ s ∈ allowed S n, ((w i s * unitCoeff kind sup i s n : ℚ) : ℂ) * (y : ℂ) ^ n =
        ∑ s ∈ allowed S n ∪ F, ((w i s * unitCoeff kind sup i s n : ℚ) : ℂ) * (y : ℂ) ^ n := by
      refine sum_subset subset_union_left fun s hs no => ?_
      have hF := (mem s).mp ((mem_union.mp hs).resolve_left no)
      have z : unitCoeff kind sup i s n = 0 := by
        by_contra nz
        refine no (mem_filter.mpr ⟨mem_range.mpr ?_, hF.1, hF.2.1⟩)
        exact Nat.lt_succ_of_le ((unitCoeff_support kind sup nz).2 hF.1)
      rw [z, mul_zero, Rat.cast_zero, zero_mul]
    rw [swap]
    symm
    refine (sum_subset subset_union_right fun s hs no => ?_).trans (sum_congr rfl fun s _ => by push_cast; ring)
    have hA := (mem_filter.mp ((mem_union.mp hs).resolve_right no)).2
    have z : w i s = 0 := by
      by_contra nz
      exact no ((mem s).mpr ⟨hA.1, hA.2, nz⟩)
    rw [z, Rat.cast_zero, zero_mul]
  rw [valueAt, tsum_congr e, total.tsum_eq]
  push_cast
  rfl

/-! ## Rational combinations -/

variable {J : Type} [Fintype J] {c : J → I → ℕ → ℚ}

/-- The weights of a rational combination. -/
def mix (c : J → I → ℕ → ℚ) (l : J → ℚ) : I → ℕ → ℚ := fun i s => ∑ m, l m * c m i s

theorem mix_bound (growth : ∀ m, ∃ p, (withWeights kind sup (c m)).WeightBound p) (l : J → ℚ) :
    ∃ p, (withWeights kind sup (mix c l)).WeightBound p := by
  choose p hp using growth
  obtain ⟨D, D0, e, he⟩ := common_denominator l
  obtain ⟨N, hN⟩ := exists_nat_ge (∑ m, |l m|)
  refine ⟨D + N + ∑ m, p m, fun X => ?_⟩
  choose d d0 dle read using fun m => hp m X
  have one : 1 ≤ X + 2 := by omega
  have prod : ∏ m, d m ≤ (X + 2) ^ ∑ m, p m := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun m _ => dle m
  refine ⟨D * ∏ m, d m, Nat.mul_pos (Nat.pos_of_ne_zero D0) (prod_pos fun m _ => d0 m), ?_, fun i s hs => ⟨?_, ?_⟩⟩
  · calc D * ∏ m, d m ≤ (X + 2) ^ D * (X + 2) ^ ∑ m, p m := Nat.mul_le_mul (absorbNat D X) prod
      _ = (X + 2) ^ (D + ∑ m, p m) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right one (by omega)
  · have each (m : J) : |c m i s| ≤ (((X + 2) ^ ∑ m, p m : ℕ) : ℚ) :=
      ((read m i s hs).1).trans (by
        exact_mod_cast Nat.pow_le_pow_right one (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ m)))
    have P0 : (0 : ℚ) ≤ (((X + 2) ^ ∑ m, p m : ℕ) : ℚ) := Nat.cast_nonneg _
    calc |∑ m, l m * c m i s| ≤ ∑ m, |l m| * (((X + 2) ^ ∑ m, p m : ℕ) : ℚ) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (each m) (abs_nonneg _)
      _ = (∑ m, |l m|) * (((X + 2) ^ ∑ m, p m : ℕ) : ℚ) := (sum_mul _ _ _).symm
      _ ≤ (N : ℚ) * (((X + 2) ^ ∑ m, p m : ℕ) : ℚ) := mul_le_mul_of_nonneg_right hN P0
      _ ≤ (((X + 2) ^ (D + N + ∑ m, p m) : ℕ) : ℚ) := by
          have h : N * (X + 2) ^ ∑ m, p m ≤ (X + 2) ^ (D + N + ∑ m, p m) :=
            calc N * (X + 2) ^ ∑ m, p m ≤ (X + 2) ^ N * (X + 2) ^ ∑ m, p m :=
                  Nat.mul_le_mul_right _ (absorbNat N X)
              _ = (X + 2) ^ (N + ∑ m, p m) := (pow_add _ _ _).symm
              _ ≤ _ := Nat.pow_le_pow_right one (by omega)
          exact_mod_cast h
  · choose z hz using fun m => (read m i s hs).2
    choose k hk using fun m => dvd_prod_of_mem d (mem_univ m)
    refine ⟨∑ m, e m * (k m * z m), ?_⟩
    change _ = ((D * ∏ m, d m : ℕ) : ℚ) * ∑ m, l m * c m i s
    rw [mul_sum, Int.cast_sum]
    refine sum_congr rfl fun m _ => ?_
    have hk' : ((∏ m, d m : ℕ) : ℚ) = d m * k m := by exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) (hk m)
    push_cast at hk' ⊢
    have hz' : (z m : ℚ) = d m * c m i s := hz m
    rw [hk', he m, hz']
    ring

end Sums

/-! ## The dimension -/

/-- If a rational combination of `x_i` is rational exactly when the combination of the vectors `w_i` has finite support, then the
dimension over `ℚ` spanned by `1` and the `x_i` is one plus the rank of the `w_i` modulo vectors of finite support. -/
theorem rank_of_criterion {J M : Type} [Fintype J] (x : J → ℂ) (w : J → M → ℚ)
    (crit : ∀ l : J → ℚ, (∃ q : ℚ, (q : ℂ) = ∑ m, (l m : ℂ) * x m) ↔
      (fun n => ∑ m, l m * w m n) ∈ finiteVectors M) :
    Module.finrank ℚ (Submodule.span ℚ (insert (1 : ℂ) (Set.range x))) =
      1 + Module.finrank ℚ (Submodule.span ℚ (Set.range fun m => (finiteVectors M).mkQ (w m))) := by
  let P : Submodule ℚ ℂ := Submodule.span ℚ {1}
  let Q : Submodule ℚ ℂ := Submodule.span ℚ (insert (1 : ℂ) (Set.range x))
  let G := Fintype.linearCombination ℚ fun m => P.mkQ (x m)
  let H := Fintype.linearCombination ℚ fun m => (finiteVectors M).mkQ (w m)
  have ker : G.ker = H.ker := by
    ext l
    have g : G l = P.mkQ (∑ m, (l m : ℂ) * x m) := by
      simp only [G, Fintype.linearCombination_apply, ← map_smul, ← map_sum, Rat.smul_def]
    have h : H l = (finiteVectors M).mkQ fun n => ∑ m, l m * w m n := by
      simp only [H, Fintype.linearCombination_apply, ← map_smul, ← map_sum]
      congr 1
      funext n
      simp [Finset.sum_apply]
    rw [LinearMap.mem_ker, LinearMap.mem_ker, g, h, Submodule.mkQ_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero, ← crit l, Submodule.mem_span_singleton]
    simp only [Rat.smul_def, mul_one]
  have ranks : Module.finrank ℚ G.range = Module.finrank ℚ H.range := by
    have a := G.finrank_range_add_finrank_ker
    have b := H.finrank_range_add_finrank_ker
    rw [ker] at a
    omega
  have finite : FiniteDimensional ℚ Q := FiniteDimensional.span_of_finite ℚ ((Set.finite_range x).insert 1)
  have le : P ≤ Q := Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have one : P.mkQ 1 = 0 :=
    (Submodule.Quotient.mk_eq_zero P).mpr (Submodule.subset_span (Set.mem_singleton _))
  have total := (P.mkQ.domRestrict Q).finrank_range_add_finrank_ker
  have r : (P.mkQ.domRestrict Q).range = G.range := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, Set.image_insert_eq, one, Submodule.span_insert_zero,
      Fintype.range_linearCombination, ← Set.range_comp]
    rfl
  have k : Module.finrank ℚ (P.mkQ.domRestrict Q).ker = 1 := by
    rw [LinearMap.ker_domRestrict, Submodule.ker_mkQ, (Submodule.comapSubtypeEquivOfLe le).finrank_eq]
    exact finrank_span_singleton one_ne_zero
  rw [r, k, ranks, Fintype.range_linearCombination] at total
  exact total.symm.trans (add_comm _ _)

/-- **Article I, Section 13, remark after Theorem 13.4**: "At `1/b`, `b ≥ 2` an integer, the dimension over `ℚ` spanned by `1` and a
finite list of such sums is one plus the rank of their weight vectors over `ℚ` modulo finitely supported vectors." The types `Θ_i`
are distinct (`kind` injective) and common to the list; the sum `m` is `∑_i ∑_{s ∈ M_S} c_{m,i}(s) Θ_i(z^s)`, with the bounds of the
theorem for its weights; its weight vector is `(i, s) ↦ c_{m,i}(s)`, `s ∈ M_S`. Uses: input (a), through Theorem 13.4.
Difference: also for negative `b`, `|b| ≥ 2`. The sums are taken over one list of types; a list whose entries use fewer types has
zero weights in the others. -/
theorem scalar_linear_rank [ExternalInput.Evertse] {S : Alphabet} (hs : PrimeSet S) {I J : Type} [Fintype I] [Fintype J]
    (kind : I → Option BasisSeed) (sup : ∀ r, ((kind r).elim 0 BasisSeed.g).primeFactors ⊆ S)
    (distinct : Function.Injective kind) (c : J → I → ℕ → ℚ)
    (growth : ∀ m, ∃ p, (withWeights kind sup (c m)).WeightBound p) {b : ℤ} (hb : 2 ≤ |b|) :
    let x : J → ℂ := fun m => ∑ i, valueAt ((b : ℂ)⁻¹) (input (withWeights kind sup (c m)).columns i)
    Module.finrank ℚ (Submodule.span ℚ (insert (1 : ℂ) (Set.range x))) =
      1 + Module.finrank ℚ (Submodule.span ℚ (Set.range fun m =>
        (finiteVectors {a : I × ℕ // 0 < a.2 ∧ a.2.primeFactors ⊆ S}).mkQ fun a => c m a.val.1 a.val.2)) := by
  intro x
  have pt : ((point b : ℚ) : ℂ) = (b : ℂ)⁻¹ := by
    rw [point]
    push_cast
    rfl
  have norm : ‖((point b : ℚ) : ℂ)‖ < 1 := by
    have h := pointRealNorm hb
    rw [← Complex.ofReal_ratCast, Complex.norm_real]
    exact h
  have mark := pointMark hb
  have sm (w : I → ℕ → ℚ) (hw : ∃ p, (withWeights kind sup w).WeightBound p) (i : I) :
      Summable (termAt ((point b : ℚ) : ℂ) (input (withWeights kind sup w).columns i)) := by
    obtain ⟨p, hp⟩ := hw
    obtain ⟨C, cost⟩ := inputCost (withWeights kind sup w) hp
    have h := BridgeDescent.summable_input (withWeights kind sup w) hp mark.ne_zero
      (.inl (NumberField.InfinitePlace.mk (Rat.castHom ℂ))) mark.inside.2 (Rat.castHom ℂ) (fun _ => rfl) i
    exact h.of_norm
  refine rank_of_criterion x _ fun l => ?_
  have value : ∑ m, (l m : ℂ) * x m =
      ∑ i, valueAt ((point b : ℚ) : ℂ) (input (withWeights kind sup (mix c l)).columns i) := by
    simp only [x, ← pt, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [valueAt, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun m _ => (sm (c m) (growth m) i).mul_left _]
    refine tsum_congr fun n => ?_
    simp only [termAt, coeff_input, mix]
    push_cast
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun m _ => ?_
    ring
  rw [value]
  have supports : (fun a : {a : I × ℕ // 0 < a.2 ∧ a.2.primeFactors ⊆ S} => ∑ m, l m * c m a.val.1 a.val.2) ∈
      finiteVectors _ ↔ ∀ i, (Scalar.supportedWeights (withWeights kind sup (mix c l)) i).Finite := by
    constructor
    · intro h i
      have h' : (Function.support fun a : {a : I × ℕ // 0 < a.2 ∧ a.2.primeFactors ⊆ S} =>
        ∑ m, l m * c m a.val.1 a.val.2).Finite := h
      refine (h'.image fun a => a.val.2).subset ?_
      rintro s ⟨pos, sub, ne⟩
      exact ⟨⟨(i, s), pos, sub⟩, ne, rfl⟩
    · intro h
      have u := Set.finite_iUnion fun i => (h i).image fun s => (i, s)
      refine Set.Finite.of_finite_image (f := Subtype.val) (u.subset ?_) Subtype.val_injective.injOn
      rintro _ ⟨⟨⟨i, s⟩, pos, sub⟩, ne, rfl⟩
      exact Set.mem_iUnion.mpr ⟨i, s, ⟨pos, sub, ne⟩, rfl⟩
  rw [supports]
  constructor
  · rintro ⟨q, hq⟩
    by_contra no
    push Not at no
    obtain ⟨p, hp⟩ := mix_bound kind sup growth l
    have tr := BridgeDescent.scalarcells_markOne_any hs (withWeights kind sup (mix c l)) hp distinct
      (no.imp fun _ h => h) (Rat.castHom ℂ) mark (pointGenerates b)
    have e : (Rat.castHom ℂ) (point b) = ((point b : ℚ) : ℂ) := rfl
    rw [e, ← hq] at tr
    exact tr (isAlgebraic_algebraMap (R := ℚ) (A := ℂ) q)
  · intro fin
    choose q hq using fun i => finite_rational kind sup norm (mix c l) i (fin i)
    refine ⟨∑ i, q i, ?_⟩
    rw [Rat.cast_sum]
    exact (sum_congr rfl fun i _ => hq i).symm

end CandidateI.Opening
end
