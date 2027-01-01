import ArticleOne.BNormal
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Article I, Section 15.1, the normalized modulus

* `topExponent S M g`: `e_g = max_{p ∣ g} ⌈ν_p(M)/ν_p(g)⌉`.
* `normalized_modulus`: for `M_0` the largest divisor of `M` coprime to every base, the modulus `M_0 ∏ g^{e_g}` is a
  multiple of `M`; `e_g` is its valuation at `g` and its quotient by `g^{e_g}` is coprime to `g`; every weight with modulus
  `M` is a weight with the new modulus and the same `b` and `D`.
* `normalized_size`: its logarithm is `O_S(log(2M))`.
No external input is used.
-/

set_option autoImplicit false
open ArticleI Finset

namespace CandidateI.Sections
noncomputable section

variable {S : Alphabet}

/-- `e_g = max_{p ∣ g} ⌈ν_p(M)/ν_p(g)⌉`, over the primes `p`. -/
def topExponent (M g : ℕ) : ℕ :=
  g.primeFactors.sup fun p => ⌈((M.factorization p : ℚ) / g.factorization p)⌉₊

/-- `M_0` is the largest divisor of `M` coprime to every base. -/
def IsFreePart (S : Alphabet) (M M₀ : ℕ) : Prop :=
  IsGreatest {d : ℕ | d ∣ M ∧ ∀ g ∈ S, d.Coprime g} M₀

theorem freePart_exists (S : Alphabet) {M : ℕ} (hM : 0 < M) : ∃ M₀, IsFreePart S M M₀ := by
  have fin : {d : ℕ | d ∣ M ∧ ∀ g ∈ S, d.Coprime g}.Finite :=
    (Set.finite_Iic M).subset fun d hd => Nat.le_of_dvd hM hd.1
  obtain ⟨m, hm⟩ := fin.exists_maximal ⟨1, one_dvd _, fun g _ => Nat.coprime_one_left g⟩
  refine ⟨m, hm.1, fun d hd => ?_⟩
  by_contra lt
  exact lt (hm.2 hd (not_le.mp lt).le)

theorem dvd_freePart {M M₀ d : ℕ} (hM : 0 < M) (h : IsFreePart S M M₀) (dM : d ∣ M)
    (cop : ∀ g ∈ S, d.Coprime g) : d ∣ M₀ := by
  have mem : Nat.lcm M₀ d ∈ {d : ℕ | d ∣ M ∧ ∀ g ∈ S, d.Coprime g} :=
    ⟨Nat.lcm_dvd h.1.1 dM, fun g hg => Nat.Coprime.of_dvd_left (Nat.lcm_dvd_mul M₀ d)
      (Nat.Coprime.mul_left (h.1.2 g hg) (cop g hg))⟩
  have pos : 0 < Nat.lcm M₀ d := Nat.pos_of_dvd_of_pos mem.1 hM
  have eq : Nat.lcm M₀ d = M₀ := le_antisymm (h.2 mem) (Nat.le_of_dvd pos (Nat.dvd_lcm_left _ _))
  exact eq ▸ Nat.dvd_lcm_right M₀ d

theorem le_topExponent {M g p : ℕ} (hp : p.Prime) (hg : g ≠ 0) (pg : p ∣ g) :
    M.factorization p ≤ topExponent M g * g.factorization p := by
  have pos : 0 < g.factorization p := hp.factorization_pos_of_dvd hg pg
  have h1 : ⌈((M.factorization p : ℚ) / g.factorization p)⌉₊ ≤ topExponent M g :=
    Finset.le_sup (f := fun p => ⌈((M.factorization p : ℚ) / g.factorization p)⌉₊)
      (Nat.mem_primeFactors.mpr ⟨hp, pg, hg⟩)
  have h2 : ((M.factorization p : ℚ) / g.factorization p) ≤ topExponent M g :=
    (Nat.le_ceil _).trans (by exact_mod_cast h1)
  rw [div_le_iff₀ (by exact_mod_cast pos)] at h2
  exact_mod_cast h2

theorem topExponent_le {M g : ℕ} (hM : 0 < M) : topExponent M g ≤ Nat.log 2 M := by
  refine Finset.sup_le fun p hp => Nat.ceil_le.mpr ?_
  obtain ⟨pp, pg, g0⟩ := Nat.mem_primeFactors.mp hp
  have pos : 1 ≤ g.factorization p := pp.factorization_pos_of_dvd g0 pg
  have h1 : M.factorization p ≤ Nat.log 2 M :=
    Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left pp.two_le _).trans
      (Nat.le_of_dvd hM (Nat.ordProj_dvd M p)))
  calc (M.factorization p : ℚ) / g.factorization p ≤ M.factorization p :=
        div_le_self (Nat.cast_nonneg _) (by exact_mod_cast pos)
    _ ≤ Nat.log 2 M := by exact_mod_cast h1

theorem val_of_coprime {g e N : ℕ} (hg : 1 < g) (hN : 0 < N) (cop : N.Coprime g) :
    padicValNat g (g ^ e * N) = e := by
  have ne : g ^ e * N ≠ 0 := by positivity
  refine eq_of_forall_le_iff fun k => ?_
  rw [← padicValNat_dvd_iff_le_of_ne_one hg.ne' ne]
  constructor
  · intro h
    by_contra lt
    have h1 : g ^ e * g ∣ g ^ e * N := by
      rw [← pow_succ]
      exact (pow_dvd_pow g (by omega)).trans h
    have h2 : g ∣ N := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
    have h3 : g ∣ 1 := cop ▸ Nat.dvd_gcd h2 dvd_rfl
    exact hg.ne' (Nat.dvd_one.mp h3)
  · exact fun h => (pow_dvd_pow g h).trans (dvd_mul_right _ _)

/-- **Section 15.1**, "Normalize the modulus of the index by replacing `M` by `M_0 ∏_g g^{e_g}`": the new modulus is a
multiple of the old one; `e_g` is its valuation at `g` and its quotient by `g^{e_g}` is coprime to `g`; the residue classes are
refined without increasing `b` or `D`. Uses: none. Difference: none. -/
theorem normalized_modulus (hs : I6B.Bases S) {M M₀ : ℕ} (hM : 0 < M) (h : IsFreePart S M M₀) :
    let M' := M₀ * ∏ g : S, g.val ^ topExponent M g
    0 < M' ∧ M ∣ M' ∧
    (∀ g : S, padicValNat g M' = topExponent M g ∧ (M' / g.val ^ topExponent M g).Coprime g) ∧
    ∀ {b D : ℕ} (a : I6B.Weight S M b D), ∃ a' : I6B.Weight S M' b D, a'.seq = a.seq := by
  intro M'
  have M₀pos : 0 < M₀ := Nat.pos_of_dvd_of_pos h.1.1 hM
  have gpos (g : S) : 0 < g.val := lt_trans Nat.zero_lt_one (hs.gt g)
  have pos : 0 < M' := Nat.mul_pos M₀pos (Finset.prod_pos fun g _ => pow_pos (gpos g) _)
  have dvd : M ∣ M' := by
    rw [← Nat.factorization_le_iff_dvd hM.ne' pos.ne']
    intro p
    by_cases pp : p.Prime
    swap
    · rw [Nat.factorization_eq_zero_of_not_prime _ pp]
      exact Nat.zero_le _
    by_cases ex : ∃ g : S, p ∣ g.val
    · obtain ⟨g, pg⟩ := ex
      have d1 : g.val ^ topExponent M g ∣ M' :=
        (Finset.dvd_prod_of_mem (fun g : S => g.val ^ topExponent M g) (mem_univ g)).trans (dvd_mul_left _ _)
      have h1 := (Nat.factorization_le_iff_dvd (pow_pos (gpos g) _).ne' pos.ne').mpr d1 p
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1
      exact (le_topExponent pp (gpos g).ne' pg).trans h1
    · push Not at ex
      have d1 : p ^ M.factorization p ∣ M₀ := dvd_freePart hM h (Nat.ordProj_dvd M p) fun g hg =>
        Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd pp).mpr (ex ⟨g, hg⟩))
      exact (pp.pow_dvd_iff_le_factorization pos.ne').mp (d1.trans (dvd_mul_right _ _))
  refine ⟨pos, dvd, fun g => ?_, fun a => ⟨a.refineMod pos, a.refine_seq pos dvd⟩⟩
  let N := M₀ * ∏ k ∈ univ.erase g, k.val ^ topExponent M k
  have split : M' = g.val ^ topExponent M g * N := by
    simp only [M', N]
    rw [← Finset.mul_prod_erase univ _ (mem_univ g)]
    ring
  have Npos : 0 < N := Nat.mul_pos M₀pos (Finset.prod_pos fun g _ => pow_pos (gpos g) _)
  have cop : N.Coprime g := Nat.Coprime.mul_left (h.1.2 g g.property) (Nat.Coprime.prod_left fun k hk =>
    Nat.Coprime.pow_left _ (hs.cop (Finset.mem_erase.mp hk).1))
  refine ⟨by rw [split]; exact val_of_coprime (hs.gt g) Npos cop, ?_⟩
  rw [split, Nat.mul_div_cancel_left _ (pow_pos (gpos g) _)]
  exact cop

/-- **Section 15.1**: the normalization "costs `O_S(log(2M))` in logarithmic size". Uses: none. Difference: none. -/
theorem normalized_size (hs : I6B.Bases S) : ∃ C : ℝ, ∀ M M₀ : ℕ, 0 < M → IsFreePart S M M₀ →
    Real.log ((M₀ * ∏ g : S, g.val ^ topExponent M g : ℕ) : ℝ) ≤ C * Real.log (2 * M) := by
  refine ⟨1 + ∑ g : S, Real.log g / Real.log 2, fun M M₀ hM h => ?_⟩
  have M₀pos : 0 < M₀ := Nat.pos_of_dvd_of_pos h.1.1 hM
  have g1 (g : S) : (1 : ℝ) < (g.val : ℝ) := by exact_mod_cast hs.gt g
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have mono : Real.log M ≤ Real.log (2 * M) := Real.log_le_log (by linarith) (by linarith)
  have one : Real.log M₀ ≤ Real.log (2 * M) :=
    (Real.log_le_log (by exact_mod_cast M₀pos) (by exact_mod_cast Nat.le_of_dvd hM h.1.1)).trans mono
  have term (g : S) : (topExponent M g : ℝ) * Real.log g ≤ Real.log g / Real.log 2 * Real.log (2 * M) := by
    have t : (topExponent M g : ℝ) * Real.log 2 ≤ Real.log M := by
      rw [← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (topExponent_le hM)).trans (Nat.pow_log_le_self 2 hM.ne')
    have lg : 0 < Real.log g := Real.log_pos (g1 g)
    rw [div_mul_eq_mul_div, le_div_iff₀ l2]
    calc (topExponent M g : ℝ) * Real.log g * Real.log 2 = Real.log g * (topExponent M g * Real.log 2) := by ring
      _ ≤ Real.log g * Real.log (2 * M) := mul_le_mul_of_nonneg_left (t.trans mono) lg.le
  push_cast
  rw [Real.log_mul (by positivity) (Finset.prod_ne_zero_iff.mpr fun g _ => (pow_pos (by linarith [g1 g]) _).ne'),
    Real.log_prod (fun g _ => (pow_pos (by linarith [g1 g]) _).ne'), add_mul, one_mul, Finset.sum_mul]
  refine add_le_add one (Finset.sum_le_sum fun g _ => ?_)
  rw [Real.log_pow]
  exact term g

end
end CandidateI.Sections
