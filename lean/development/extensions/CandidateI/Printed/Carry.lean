import FilterCarries
import CandidateI.PrincipalNotation

/-!
# Lemma 11.1 (`carry`): tied valuations

Article I, Section 11 (`filters.tex`, lines 23 to 88). The development uses the valuation bound for
the filters inside its own construction (`I4Descenso.carry`). Here the lemma is stated for the printed
list of boxes:

* the near box of a prime `p ∣ Q` is `(Q/p) ∏_{p' ≠ p} p'^{⌈κ log_{p'} Q⌉}`, and occurs once;
* a small box is at most `C Q^{1 - 3κ/4}`, with a fixed constant `C`;
* each degree `e` satisfies the printed congruence `e b / p^{ν_p(b)} ≡ 1 (mod p^{N+1})`, `p ∈ S`.
-/

set_option autoImplicit false

open ArticleI Finset
open scoped Classical

noncomputable section
namespace CandidateI.Printed

/-- The printed congruence for one positive degree `e` of the box `b`, at the prime `p`. -/
def CarryDegree (N p b e : ℕ) : Prop :=
  0 < e ∧ e * (b / p ^ b.factorization p) ≡ 1 [MOD p ^ (N + 1)]

/-- **Lemma 11.1 (`carry`), first part.** For a nonempty set of `a ≤ N` active boxes with one
positive degree each, `A_* = ∑ e_b b` and `v₀ = min ν_p(b)` satisfy
`0 ≤ ν_p(A_*) - v₀ ≤ (a - 1)/(p - 1)`. Uses: none. -/
theorem tied_valuations {p N : ℕ} (hp : p.Prime) {ι : Type} (A : Finset ι) (ne : A.Nonempty)
    (card : #A ≤ N) (b e : ι → ℕ) (pos : ∀ i ∈ A, 0 < b i)
    (degrees : ∀ i ∈ A, CarryDegree N p (b i) (e i)) :
    0 ≤ ((∑ i ∈ A, e i * b i).factorization p : ℝ) - A.inf' ne (fun i => (b i).factorization p) ∧
      ((∑ i ∈ A, e i * b i).factorization p : ℝ) - A.inf' ne (fun i => (b i).factorization p) ≤
        ((#A : ℝ) - 1) / ((p : ℝ) - 1) := by
  set v := A.inf' ne fun i => (b i).factorization p with hv
  have total : 0 < ∑ i ∈ A, e i * b i :=
    Finset.sum_pos (fun i hi => Nat.mul_pos (degrees i hi).1 (pos i hi)) ne
  have supp (i : ι) (d : ℕ) : d ∈ (Polynomial.X ^ e i : Polynomial ℤ).support ↔ d = e i := by
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow]
    split <;> simp_all
  obtain ⟨low, high⟩ := Manuscript.tiedFilterShifts p N v hp A.toList
    (by rw [Finset.length_toList]; exact card) b e (fun i => Polynomial.X ^ e i)
    (fun i hi => pos i (Finset.mem_toList.mp hi))
    (fun i hi => ⟨(supp i _).mpr rfl, (degrees i (Finset.mem_toList.mp hi)).1.ne'⟩)
    (fun i hi d hd _ => by
      rw [(supp i d).mp hd]
      exact (degrees i (Finset.mem_toList.mp hi)).2)
    (fun i hi => Finset.inf'_le _ (Finset.mem_toList.mp hi))
    (by
      obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' ne fun i => (b i).factorization p
      exact ⟨i, Finset.mem_toList.mpr hi, h.symm⟩)
  rw [Finset.sum_map_toList] at low high
  have le : v ≤ (∑ i ∈ A, e i * b i).factorization p :=
    (hp.pow_dvd_iff_le_factorization total.ne').mp low
  have bound := high ((∑ i ∈ A, e i * b i).factorization p - v)
    (by rw [Nat.add_sub_cancel' le]; exact Nat.ordProj_dvd _ _)
  rw [Finset.length_toList] at bound
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr le), ?_⟩
  have p1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [le_div_iff₀ p1, ← Nat.cast_sub le]
  have : (((∑ i ∈ A, e i * b i).factorization p - v : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) + 1 ≤ #A := by
    exact_mod_cast bound
  rw [Nat.cast_sub hp.one_le, Nat.cast_one] at this
  linarith

/-- The near box `𝔟_p = (Q/p) ∏_{p' ∈ S, p' ≠ p} p'^{⌈κ log_{p'} Q⌉}`. -/
def nearBox (S : Alphabet) (κ : ℝ) (Q p : ℕ) : ℕ :=
  Q / p * ∏ p' ∈ S.erase p, p' ^ ⌈κ * (Real.log Q / Real.log p')⌉₊

/-- **Lemma 11.1 (`carry`), second part.** Let `Q` be supported on `S` and large in terms of `S`,
`κ`, `C`, `N` and the fixed integer `f`. Take a nonempty set of at most `N` active boxes, each a near
box of a prime `p ∣ Q` (occurring once) or a small box, with one positive degree each. If
`Q ∣ f A_*`, then every active box is some `𝔟_p` with `p ∣ f`. Uses: none. -/
theorem carry_active {S : Alphabet} (hS : PrimeSet S) {κ C : ℝ} (hκ : 0 < κ) (N f : ℕ)
    (hf : 0 < f) : ∃ Q₀ : ℕ, ∀ Q, Q₀ ≤ Q → Q.primeFactors ⊆ S →
      ∀ {ι : Type} (A : Finset ι) (b e : ι → ℕ), #A ≤ N →
        (∀ i ∈ A, (∃ p, p.Prime ∧ p ∣ Q ∧ b i = nearBox S κ Q p) ∨
          (0 < b i ∧ (b i : ℝ) ≤ C * (Q : ℝ) ^ (1 - 3 * κ / 4))) →
        (∀ i ∈ A, ∀ j ∈ A, ∀ p, p.Prime → p ∣ Q → b i = nearBox S κ Q p →
          b j = nearBox S κ Q p → i = j) →
        (∀ i ∈ A, ∀ p ∈ S, CarryDegree N p (b i) (e i)) →
        Q ∣ f * ∑ i ∈ A, e i * b i →
        ∀ i ∈ A, ∃ p, p.Prime ∧ p ∣ Q ∧ p ∣ f ∧ b i = nearBox S κ Q p := by
  let M := ∏ p ∈ S, p
  have Mpos : 0 < M := Finset.prod_pos fun p hp => (hS p hp).pos
  obtain ⟨Q₀, hQ₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop (show 0 < 3 * κ / 4 by linarith)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop ((f : ℝ) * M ^ N * C))
  refine ⟨max Q₀ 1, ?_⟩
  intro Q large supp ι A b e card boxes once degrees dvd i hi
  have Qpos : 0 < Q := (le_max_right _ _).trans large
  have big := hQ₀ Q ((le_max_left _ _).trans large)
  change (f : ℝ) * M ^ N * C < (Q : ℝ) ^ (3 * κ / 4) at big
  have inS {p : ℕ} (hp : p.Prime) (h : p ∣ Q) : p ∈ S :=
    supp (Nat.mem_primeFactors.mpr ⟨hp, h, Qpos.ne'⟩)
  have near0 (p : ℕ) (hp : p.Prime) (h : p ∣ Q) : 0 < nearBox S κ Q p :=
    Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd Qpos h) hp.pos)
      (Finset.prod_pos fun p' h' => pow_pos (hS p' (Finset.mem_of_mem_erase h')).pos _)
  have bpos (j : ι) (hj : j ∈ A) : 0 < b j := by
    rcases boxes j hj with ⟨p, hp, h, eq⟩ | h
    · rw [eq]; exact near0 p hp h
    · exact h.1
  have ne : A.Nonempty := ⟨i, hi⟩
  -- no small box is active
  have isNear (j : ι) (hj : j ∈ A) : ∃ p, p.Prime ∧ p ∣ Q ∧ b j = nearBox S κ Q p := by
    refine (boxes j hj).resolve_right fun ⟨_, small⟩ => ?_
    have total : 0 < ∑ i ∈ A, e i * b i := by
      refine Nat.pos_of_ne_zero fun z => ?_
      by_cases emp : S.Nonempty
      · obtain ⟨p, hp⟩ := emp
        have := (Finset.sum_eq_zero_iff.mp z) j hj
        rcases Nat.mul_eq_zero.mp this with h | h
        · exact (degrees j hj p hp).1.ne' h
        · exact (bpos j hj).ne' h
      · have one : Q = 1 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp emp, Finset.subset_empty,
            Nat.primeFactors_eq_empty] at supp
          omega
        have h1 : (1 : ℝ) ≤ b j := by exact_mod_cast bpos j hj
        have h2 : (1 : ℝ) ≤ f := by exact_mod_cast hf
        have h3 : (1 : ℝ) ≤ (M : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast Mpos)
        rw [one, Nat.cast_one, Real.one_rpow] at big small
        have h4 : (1 : ℝ) ≤ f * (M : ℝ) ^ N := one_le_mul_of_one_le_of_one_le h2 h3
        nlinarith
    have div : Q ∣ f * M ^ N * b j := by
      refine (Nat.factorization_le_iff_dvd Qpos.ne'
        (Nat.mul_pos (Nat.mul_pos hf (pow_pos Mpos N)) (bpos j hj)).ne').mp fun p => ?_
      by_cases hp : p ∈ Q.primeFactors
      swap
      · rw [Finsupp.notMem_support_iff.mp hp]
        exact Nat.zero_le _
      have hpS := supp hp
      have pp := hS p hpS
      have h1 := (Nat.factorization_le_iff_dvd Qpos.ne' (Nat.mul_pos hf total).ne').mpr dvd p
      rw [Nat.factorization_mul hf.ne' total.ne', Finsupp.add_apply] at h1
      have h2 := (tied_valuations pp A ne card b e bpos fun i hi => degrees i hi p hpS).2
      have h3 : A.inf' ne (fun i => (b i).factorization p) ≤ (b j).factorization p :=
        Finset.inf'_le _ hj
      have h4 : N ≤ (M ^ N).factorization p :=
        (pp.pow_dvd_iff_le_factorization (pow_pos Mpos N).ne').mp
          (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hpS) N)
      have h5 : ((#A : ℝ) - 1) / ((p : ℝ) - 1) ≤ N := by
        have p2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
        have c1 : (1 : ℝ) ≤ #A := by exact_mod_cast ne.card_pos
        have cN : (#A : ℝ) ≤ N := by exact_mod_cast card
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      have h6 : (∑ i ∈ A, e i * b i).factorization p ≤
          A.inf' ne (fun i => (b i).factorization p) + N := by
        obtain ⟨c, hc⟩ : ∃ c : ℕ, c = A.inf' ne (fun i => (b i).factorization p) := ⟨_, rfl⟩
        rw [← hc] at h2 ⊢
        have : ((∑ i ∈ A, e i * b i).factorization p : ℝ) ≤ (c : ℝ) + N := by linarith
        exact_mod_cast this
      rw [Nat.factorization_mul (Nat.mul_pos hf (pow_pos Mpos N)).ne' (bpos j hj).ne',
        Nat.factorization_mul hf.ne' (pow_pos Mpos N).ne', Finsupp.add_apply, Finsupp.add_apply]
      omega
    have le : (Q : ℝ) ≤ f * M ^ N * b j := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hf (pow_pos Mpos N)) (bpos j hj)) div
    have Q0 : (0 : ℝ) < Q := by exact_mod_cast Qpos
    have split : (Q : ℝ) = (Q : ℝ) ^ (3 * κ / 4) * (Q : ℝ) ^ (1 - 3 * κ / 4) := by
      rw [← Real.rpow_add Q0, show 3 * κ / 4 + (1 - 3 * κ / 4) = 1 by ring, Real.rpow_one]
    have q0 : 0 < (Q : ℝ) ^ (1 - 3 * κ / 4) := Real.rpow_pos_of_pos Q0 _
    have h1 := mul_lt_mul_of_pos_right big q0
    rw [← split] at h1
    have h2 := mul_le_mul_of_nonneg_left small (show (0 : ℝ) ≤ f * M ^ N by positivity)
    nlinarith
  obtain ⟨p, hp, pQ, eq⟩ := isNear i hi
  refine ⟨p, hp, pQ, ?_, eq⟩
  by_contra pf
  have hpS := inS hp pQ
  let ν := Q.factorization p
  have pν : p ^ ν ∣ Q := Nat.ordProj_dvd Q p
  -- the other active boxes are divisible by the full power of `p`
  have other (j : ι) (hj : j ∈ A) (ji : j ≠ i) : p ^ ν ∣ b j := by
    obtain ⟨p', hp', pQ', eq'⟩ := isNear j hj
    have ne' : p' ≠ p := by
      rintro rfl
      exact ji (once j hj i hi p' hp' pQ' eq' eq)
    rw [eq', nearBox]
    refine Dvd.dvd.mul_right ?_ _
    refine Nat.Coprime.dvd_of_dvd_mul_left (k := p ^ ν) (m := p') (n := Q / p') ?_ ?_
    · exact Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hp').mpr ne'.symm)
    · rw [Nat.mul_div_cancel' pQ']
      exact pν
  have sum : p ^ ν ∣ ∑ j ∈ A, e j * b j :=
    (Nat.Coprime.pow_left ν ((Nat.Prime.coprime_iff_not_dvd hp).mpr pf)).dvd_of_dvd_mul_left
      (pν.trans dvd)
  rw [← Finset.add_sum_erase A _ hi] at sum
  have rest : p ^ ν ∣ ∑ j ∈ A.erase i, e j * b j :=
    Finset.dvd_sum fun j hj =>
      (other j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)).mul_left _
  have self : p ^ ν ∣ e i * b i := (Nat.dvd_add_left rest).mp sum
  have unit : Nat.Coprime p (e i) := by
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_
    have c := (degrees i hi p hpS).2
    have c' : e i * (b i / p ^ (b i).factorization p) ≡ 1 [MOD p] :=
      c.of_dvd (dvd_pow_self p (Nat.succ_ne_zero N))
    have z : e i * (b i / p ^ (b i).factorization p) ≡ 0 [MOD p] :=
      (Nat.modEq_zero_iff_dvd).mpr (h.mul_right _)
    have := (Nat.modEq_zero_iff_dvd).mp (c'.symm.trans z)
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have box : p ^ ν ∣ b i := (Nat.Coprime.pow_left ν unit).dvd_of_dvd_mul_left self
  rw [eq, nearBox] at box
  have cop : Nat.Coprime p (∏ p' ∈ S.erase p, p' ^ ⌈κ * (Real.log Q / Real.log p')⌉₊) :=
    Nat.Coprime.prod_right fun p' h' => Nat.Coprime.pow_right _
      ((Nat.coprime_primes hp (hS p' (Finset.mem_of_mem_erase h'))).mpr
        (Finset.ne_of_mem_erase h').symm)
  have quot : p ^ ν ∣ Q / p := (Nat.Coprime.pow_left ν cop).dvd_of_dvd_mul_right box
  refine Nat.pow_succ_factorization_not_dvd Qpos.ne' hp ?_
  have := Nat.mul_dvd_mul_left p quot
  rwa [Nat.mul_div_cancel' pQ, ← pow_succ'] at this

/-- **Lemma 11.1 (`carry`), last sentence.** For large `Q` no such sum `A_*` is a multiple of `Q`.
Uses: none. -/
theorem carry_no_multiple {S : Alphabet} (hS : PrimeSet S) {κ C : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∃ Q₀ : ℕ, ∀ Q, Q₀ ≤ Q → Q.primeFactors ⊆ S →
      ∀ {ι : Type} (A : Finset ι) (b e : ι → ℕ), A.Nonempty → #A ≤ N →
        (∀ i ∈ A, (∃ p, p.Prime ∧ p ∣ Q ∧ b i = nearBox S κ Q p) ∨
          (0 < b i ∧ (b i : ℝ) ≤ C * (Q : ℝ) ^ (1 - 3 * κ / 4))) →
        (∀ i ∈ A, ∀ j ∈ A, ∀ p, p.Prime → p ∣ Q → b i = nearBox S κ Q p →
          b j = nearBox S κ Q p → i = j) →
        (∀ i ∈ A, ∀ p ∈ S, CarryDegree N p (b i) (e i)) →
        ¬ Q ∣ ∑ i ∈ A, e i * b i := by
  obtain ⟨Q₀, h⟩ := carry_active (C := C) hS hκ N 1 one_pos
  refine ⟨Q₀, fun Q large supp ι A b e ne card boxes once degrees dvd => ?_⟩
  obtain ⟨i, hi⟩ := ne
  obtain ⟨p, hp, _, p1, _⟩ := h Q large supp A b e card boxes once degrees (by rwa [one_mul]) i hi
  exact hp.one_lt.ne' (Nat.dvd_one.mp p1)

end CandidateI.Printed
