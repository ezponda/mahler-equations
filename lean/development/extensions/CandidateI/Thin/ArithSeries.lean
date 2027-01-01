import CandidateI.Thin.ArithPacketPlace
import CandidateI.Thin.CompPrinted

/-!
# Lemma `thintransfer` (Article I-R9): the series half

Printed (thin.tex, proof of Lemma `thintransfer`, end of "The first packet", quoting the last step
of the proof of Lemma `transfer`): through degree `2JH` the `u_n` have a common integer
denominator `Q_U` with `log Q_U = O(M)` and cleared log houses at most `ρG + O(M)`, and
`|u_n|_v ≤ B_v (2+n)^{O(1)}` for all `n`, by "the ordinary convolution of at most `2d` factors"
and the polynomial bounds of the tails.

Two bound classes, closed under the operations that build `U = Σ_p v_p z^{j_p} (y°)^{ν_p} (f°)^{μ_p}`:
* `PolyB φ B c f`: `‖φ(f_n)‖ ≤ B (2+n)^c` for all `n` (growth at the place `φ`);
* `DenB Q m H e R f`: for `n < R`, `Q^m f_n` is an algebraic integer with house `≤ H (n+1)^e`.
`polyB_column`, `denB_column`: the bounds for one column `z^j ynu(y,ν) fmu(f°,μ)` (LT2's
`ynu`, `fmu`, `CompPrinted.lean`); `polyB_sum_smul`, `denB_sum_smul`: integer combinations.
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff X)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section

variable {E : Type*} [Field E] {F : Type*} [NormedField F]

theorem int_norm_le (z : ℤ) : ‖(z : F)‖ ≤ |(z : ℝ)| := by
  have key : ‖((z.natAbs : ℕ) : F)‖ ≤ (z.natAbs : ℝ) := by
    have := Nat.norm_cast_le (α := F) z.natAbs
    rwa [norm_one, mul_one] at this
  have e : |(z : ℝ)| = (z.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simpa using key
  · conv_lhs => rw [h]
    rw [Int.cast_neg, norm_neg]
    simpa using key

/-! ### Growth at a place -/

/-- `‖φ(f_n)‖ ≤ B (2+n)^c` for all `n`. -/
def PolyB (φ : E →+* F) (B : ℝ) (c : ℕ) (f : E⟦X⟧) : Prop :=
  ∀ n : ℕ, ‖φ (coeff n f)‖ ≤ B * (2 + (n : ℝ)) ^ c

variable (φ : E →+* F)

theorem polyB_one : PolyB φ 1 0 1 := by
  intro n
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp

theorem polyB_mono {B B' : ℝ} {c c' : ℕ} {f : E⟦X⟧} (hB : B ≤ B') (hc : c ≤ c') (hB0 : 0 ≤ B)
    (h : PolyB φ B c f) : PolyB φ B' c' f := by
  intro n
  refine (h n).trans ?_
  have h1 : (1 : ℝ) ≤ 2 + n := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  exact mul_le_mul hB (pow_le_pow_right₀ h1 hc) (by positivity) (hB0.trans hB)

theorem polyB_mul {B1 B2 : ℝ} {c1 c2 : ℕ} {f g : E⟦X⟧} (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hf : PolyB φ B1 c1 f) (hg : PolyB φ B2 c2 g) : PolyB φ (B1 * B2) (c1 + c2 + 1) (f * g) := by
  intro n
  rw [PowerSeries.coeff_mul, map_sum]
  have h2 : (0 : ℝ) ≤ 2 + n := by positivity
  have hterm : ∀ p ∈ antidiagonal n, ‖φ (coeff p.1 f * coeff p.2 g)‖ ≤
      B1 * B2 * (2 + (n : ℝ)) ^ (c1 + c2) := by
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [map_mul, norm_mul]
    have e1 : (2 + (p.1 : ℝ)) ≤ 2 + n := by
      have : p.1 ≤ n := by omega
      have : (p.1 : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have e2 : (2 + (p.2 : ℝ)) ≤ 2 + n := by
      have : p.2 ≤ n := by omega
      have : (p.2 : ℝ) ≤ n := by exact_mod_cast this
      linarith
    calc ‖φ (coeff p.1 f)‖ * ‖φ (coeff p.2 g)‖
        ≤ (B1 * (2 + (p.1 : ℝ)) ^ c1) * (B2 * (2 + (p.2 : ℝ)) ^ c2) :=
          mul_le_mul (hf p.1) (hg p.2) (norm_nonneg _) (by positivity)
      _ ≤ (B1 * (2 + (n : ℝ)) ^ c1) * (B2 * (2 + (n : ℝ)) ^ c2) := by
          gcongr
      _ = B1 * B2 * (2 + (n : ℝ)) ^ (c1 + c2) := by rw [pow_add]; ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
  have : ((n + 1 : ℕ) : ℝ) ≤ 2 + n := by push_cast; linarith
  have h0 : 0 ≤ B1 * B2 * (2 + (n : ℝ)) ^ (c1 + c2) := by positivity
  nlinarith

theorem polyB_pow {B : ℝ} {c : ℕ} {f : E⟦X⟧} (hB : 0 ≤ B) (hf : PolyB φ B c f) :
    ∀ k : ℕ, PolyB φ (B ^ k) (k * (c + 1)) (f ^ k)
  | 0 => by
    rw [pow_zero, pow_zero, zero_mul]
    exact polyB_one φ
  | k + 1 => by
    have h := polyB_mul φ (pow_nonneg hB k) hB (polyB_pow hB hf k) hf
    rw [← pow_succ, ← pow_succ] at h
    have e : (k + 1) * (c + 1) = k * (c + 1) + c + 1 := by ring
    rw [e]
    exact h

theorem polyB_prod {ι : Type*} (s : Finset ι) (f : ι → E⟦X⟧) (b : ι → ℝ) (e : ι → ℕ)
    (hb : ∀ i, 0 ≤ b i) (h : ∀ i ∈ s, PolyB φ (b i) (e i) (f i)) :
    PolyB φ (∏ i ∈ s, b i) (∑ i ∈ s, (e i + 1)) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyB_one φ
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    have h1 := polyB_mul φ (hb a) (prod_nonneg fun i _ => hb i) (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))
    have e1 : e a + 1 + ∑ i ∈ s, (e i + 1) = e a + ∑ i ∈ s, (e i + 1) + 1 := by ring
    rw [e1]
    exact h1

theorem polyB_mprod {ι : Type*} (T : ι → E⟦X⟧) {B : ℝ} {c : ℕ} (hB : 0 ≤ B)
    (hT : ∀ i, PolyB φ B c (T i)) :
    ∀ s : Multiset ι, PolyB φ (B ^ Multiset.card s) (Multiset.card s * (c + 1)) (s.map T).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simpa using polyB_one φ
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h := polyB_mul φ hB (pow_nonneg hB _) (hT a) ih
    have e1 : (Multiset.card s + 1) * (c + 1) = c + Multiset.card s * (c + 1) + 1 := by ring
    rw [e1, pow_succ, mul_comm (B ^ Multiset.card s) B]
    exact h

theorem polyB_X_pow_mul {B : ℝ} {c : ℕ} {f : E⟦X⟧} (hB : 0 ≤ B) (j : ℕ) (hf : PolyB φ B c f) :
    PolyB φ B c (X ^ j * f) := by
  intro n
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · refine (hf (n - j)).trans ?_
    have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
    gcongr
  · rw [map_zero, norm_zero]
    positivity

theorem polyB_sum_smul {Γ : Type*} (S : Finset Γ) (v : Γ → ℤ) (col : Γ → E⟦X⟧) {A B : ℝ}
    {c : ℕ} (hv : ∀ p ∈ S, |(v p : ℝ)| ≤ A) (hcol : ∀ p ∈ S, PolyB φ B c (col p)) :
    PolyB φ (S.card * A * B) c (∑ p ∈ S, (v p : E) • col p) := by
  intro n
  rw [map_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p ∈ S, ‖φ (coeff n ((v p : E) • col p))‖ ≤ A * (B * (2 + (n : ℝ)) ^ c) := by
    intro p hp
    rw [PowerSeries.coeff_smul, smul_eq_mul, map_mul, norm_mul, map_intCast]
    exact mul_le_mul ((int_norm_le _).trans (hv p hp)) (hcol p hp n) (norm_nonneg _)
      (((abs_nonneg _).trans (hv p hp)))
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  ring_nf
  exact le_refl _

/-- **Growth of one column** `z^j (y°)^ν (f°)^μ` (`ν` of size `d`, `|μ| ≤ d`). -/
theorem polyB_column {s r d : ℕ} (y : Fin s → E⟦X⟧) (fo : Fin r → E⟦X⟧) {B : ℝ} {c : ℕ}
    (hB : 1 ≤ B) (hy : ∀ σ, PolyB φ B c (y σ)) (hf : ∀ ρ, PolyB φ B c (fo ρ)) (j : ℕ)
    (ν : Sym (Option (Fin s)) d) (μ : Expo r d) :
    PolyB φ (B ^ (2 * d)) (2 * d * (c + 1) + r + 1) (X ^ j * (ynu y ν * fmu fo μ)) := by
  have hB0 : 0 ≤ B := by linarith
  refine polyB_X_pow_mul φ (pow_nonneg hB0 _) j ?_
  have h1 : PolyB φ (B ^ d) (d * (c + 1)) (ynu y ν) := by
    have hc := (card_filterMap_le id (ν : Multiset (Option (Fin s)))).trans_eq ν.2
    refine polyB_mono φ (pow_le_pow_right₀ hB hc) (Nat.mul_le_mul_right _ hc)
      (pow_nonneg hB0 _) ?_
    exact polyB_mprod φ y hB0 hy _
  have h2 : PolyB φ (B ^ d) (d * (c + 1) + r) (fmu fo μ) := by
    have h := polyB_prod φ univ (fun ρ => fo ρ ^ (μ.1 ρ : ℕ)) (fun ρ => B ^ (μ.1 ρ : ℕ))
      (fun ρ => (μ.1 ρ : ℕ) * (c + 1)) (fun ρ => pow_nonneg hB0 _)
      (fun ρ _ => polyB_pow φ hB0 (hf ρ) _)
    rw [prod_pow_eq_pow_sum, sum_add_distrib, ← sum_mul, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h
    exact polyB_mono φ (pow_le_pow_right₀ hB μ.2)
      (by have := Nat.mul_le_mul_right (c + 1) μ.2; omega) (pow_nonneg hB0 _) h
  have h3 := polyB_mul φ (pow_nonneg hB0 _) (pow_nonneg hB0 _) h1 h2
  have e1 : B ^ d * B ^ d = B ^ (2 * d) := by rw [← pow_add]; ring_nf
  have e2 : d * (c + 1) + (d * (c + 1) + r) + 1 = 2 * d * (c + 1) + r + 1 := by ring
  rw [e1, e2] at h3
  exact h3

/-! ### Denominators and houses through degree `R` -/

variable [NumberField E]

/-- For `n < R`, `Q^m f_n` is an algebraic integer with house `≤ H (n+1)^e`. -/
def DenB (Q m : ℕ) (H : ℝ) (e R : ℕ) (f : E⟦X⟧) : Prop :=
  ∀ n < R, IsIntegral ℤ ((Q : E) ^ m * coeff n f) ∧
    house ((Q : E) ^ m * coeff n f) ≤ H * ((n : ℝ) + 1) ^ e

theorem denB_one (Q R : ℕ) : DenB Q 0 1 0 R (1 : E⟦X⟧) := by
  intro n _
  rw [PowerSeries.coeff_one, pow_zero, one_mul]
  split_ifs
  · exact ⟨isIntegral_one, by rw [house_one']; simp⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have := house_natCast' (E := E) 0
    push_cast at this
    rw [this]
    simp

theorem denB_mono {Q m R : ℕ} {H H' : ℝ} {e e' : ℕ} {f : E⟦X⟧} (hH : H ≤ H') (he : e ≤ e')
    (hH0 : 0 ≤ H) (h : DenB Q m H e R f) : DenB Q m H' e' R f := by
  intro n hn
  refine ⟨(h n hn).1, (h n hn).2.trans ?_⟩
  have h1 : (1 : ℝ) ≤ n + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
  exact mul_le_mul hH (pow_le_pow_right₀ h1 he) (by positivity) (hH0.trans hH)

theorem denB_lift {Q m R : ℕ} {H : ℝ} {e : ℕ} {f : E⟦X⟧} (k : ℕ) (h : DenB Q m H e R f) :
    DenB Q (m + k) ((Q : ℝ) ^ k * H) e R f := by
  intro n hn
  obtain ⟨h1, h2⟩ := h n hn
  have eq : (Q : E) ^ (m + k) * coeff n f = (Q : E) ^ k * ((Q : E) ^ m * coeff n f) := by
    rw [pow_add]; ring
  rw [eq]
  refine ⟨((isIntegral_natCast Q).pow k).mul h1, ?_⟩
  refine (house_mul_le _ _).trans ?_
  rw [house_pow, house_natCast', mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem denB_mul {Q R m1 m2 e1 e2 : ℕ} {H1 H2 : ℝ} {f g : E⟦X⟧} (hH1 : 0 ≤ H1) (hH2 : 0 ≤ H2)
    (hf : DenB Q m1 H1 e1 R f) (hg : DenB Q m2 H2 e2 R g) :
    DenB Q (m1 + m2) (H1 * H2) (e1 + e2 + 1) R (f * g) := by
  intro n hn
  have hrw : (Q : E) ^ (m1 + m2) * coeff n (f * g) = ∑ p ∈ antidiagonal n,
      ((Q : E) ^ m1 * coeff p.1 f) * ((Q : E) ^ m2 * coeff p.2 g) := by
    rw [PowerSeries.coeff_mul, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [pow_add]; ring
  have hlt : ∀ p ∈ antidiagonal n, p.1 < R ∧ p.2 < R := by
    intro p hp
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    omega
  rw [hrw]
  refine ⟨IsIntegral.sum _ fun p hp => (hf p.1 (hlt p hp).1).1.mul (hg p.2 (hlt p hp).2).1, ?_⟩
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ p ∈ antidiagonal n, house (((Q : E) ^ m1 * coeff p.1 f) *
      ((Q : E) ^ m2 * coeff p.2 g)) ≤ H1 * H2 * ((n : ℝ) + 1) ^ (e1 + e2) := by
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have a1 : ((p.1 : ℝ) + 1) ≤ n + 1 := by
      have : (p.1 : ℝ) ≤ n := by exact_mod_cast (show p.1 ≤ n by omega)
      linarith
    have a2 : ((p.2 : ℝ) + 1) ≤ n + 1 := by
      have : (p.2 : ℝ) ≤ n := by exact_mod_cast (show p.2 ≤ n by omega)
      linarith
    refine (house_mul_le _ _).trans ?_
    calc house ((Q : E) ^ m1 * coeff p.1 f) * house ((Q : E) ^ m2 * coeff p.2 g)
        ≤ (H1 * ((p.1 : ℝ) + 1) ^ e1) * (H2 * ((p.2 : ℝ) + 1) ^ e2) :=
          mul_le_mul (hf p.1 (hlt p hp).1).2 (hg p.2 (hlt p hp).2).2 (house_nonneg _)
            (by positivity)
      _ ≤ (H1 * ((n : ℝ) + 1) ^ e1) * (H2 * ((n : ℝ) + 1) ^ e2) := by gcongr
      _ = H1 * H2 * ((n : ℝ) + 1) ^ (e1 + e2) := by rw [pow_add]; ring
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, pow_succ]
  push_cast
  have h0 : 0 ≤ H1 * H2 * ((n : ℝ) + 1) ^ (e1 + e2) := by positivity
  nlinarith

theorem denB_pow {Q R m e : ℕ} {H : ℝ} {f : E⟦X⟧} (hH : 0 ≤ H) (hf : DenB Q m H e R f) :
    ∀ k : ℕ, DenB Q (k * m) (H ^ k) (k * (e + 1)) R (f ^ k)
  | 0 => by
    rw [pow_zero, pow_zero, zero_mul, zero_mul]
    exact denB_one Q R
  | k + 1 => by
    have h := denB_mul (pow_nonneg hH k) hH (denB_pow hH hf k) hf
    rw [← pow_succ, ← pow_succ] at h
    have e1 : (k + 1) * (e + 1) = k * (e + 1) + e + 1 := by ring
    have e2 : (k + 1) * m = k * m + m := by ring
    rw [e1, e2]
    exact h

theorem denB_prod {ι : Type*} {Q R : ℕ} (s : Finset ι) (f : ι → E⟦X⟧) (m : ι → ℕ) (b : ι → ℝ)
    (e : ι → ℕ) (hb : ∀ i, 0 ≤ b i) (h : ∀ i ∈ s, DenB Q (m i) (b i) (e i) R (f i)) :
    DenB Q (∑ i ∈ s, m i) (∏ i ∈ s, b i) (∑ i ∈ s, (e i + 1)) R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using denB_one (E := E) Q R
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, sum_insert ha]
    have h1 := denB_mul (hb a) (prod_nonneg fun i _ => hb i) (h a (mem_insert_self a s))
      (ih fun i hi => h i (mem_insert_of_mem hi))
    have e1 : e a + 1 + ∑ i ∈ s, (e i + 1) = e a + ∑ i ∈ s, (e i + 1) + 1 := by ring
    rw [e1]
    exact h1

theorem denB_mprod {ι : Type*} {Q R : ℕ} (T : ι → E⟦X⟧) {H : ℝ} (hH : 0 ≤ H)
    (hT : ∀ i, DenB Q 1 H 0 R (T i)) :
    ∀ s : Multiset ι, DenB Q (Multiset.card s) (H ^ Multiset.card s) (Multiset.card s) R
      (s.map T).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simpa using denB_one (E := E) Q R
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h := denB_mul hH (pow_nonneg hH _) (hT a) ih
    have e1 : 1 + Multiset.card s = Multiset.card s + 1 := by ring
    have e2 : 0 + Multiset.card s + 1 = Multiset.card s + 1 := by ring
    rw [e1, e2] at h
    rw [pow_succ, mul_comm (H ^ Multiset.card s) H]
    exact h

theorem denB_X_pow_mul {Q m R e : ℕ} {H : ℝ} {f : E⟦X⟧} (hH : 0 ≤ H) (j : ℕ)
    (hf : DenB Q m H e R f) : DenB Q m H e R (X ^ j * f) := by
  intro n hn
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · obtain ⟨h1, h2⟩ := hf (n - j) (by omega)
    refine ⟨h1, h2.trans ?_⟩
    have : ((n - j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j
    gcongr
  · rw [mul_zero]
    refine ⟨isIntegral_zero, ?_⟩
    have := house_natCast' (E := E) 0
    push_cast at this
    rw [this]
    positivity

theorem denB_sum_smul {Γ : Type*} {Q m R e : ℕ} (S : Finset Γ) (v : Γ → ℤ) (col : Γ → E⟦X⟧)
    {A H : ℝ} (hv : ∀ p ∈ S, |(v p : ℝ)| ≤ A)
    (hcol : ∀ p ∈ S, DenB Q m H e R (col p)) :
    DenB Q m (S.card * A * H) e R (∑ p ∈ S, (v p : E) • col p) := by
  intro n hn
  have hrw : (Q : E) ^ m * coeff n (∑ p ∈ S, (v p : E) • col p) =
      ∑ p ∈ S, (v p : E) * ((Q : E) ^ m * coeff n (col p)) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    ring
  rw [hrw]
  refine ⟨IsIntegral.sum _ fun p hp => (isIntegral_algebraMap (x := v p)).mul
    (hcol p hp n hn).1, ?_⟩
  refine (house_sum_le_sum_house _ _).trans ?_
  have hterm : ∀ p ∈ S, house ((v p : E) * ((Q : E) ^ m * coeff n (col p))) ≤
      A * (H * ((n : ℝ) + 1) ^ e) := by
    intro p hp
    refine (house_mul_le _ _).trans ?_
    rw [house_intCast]
    exact mul_le_mul (by exact_mod_cast hv p hp) (hcol p hp n hn).2 (house_nonneg _)
      ((abs_nonneg _).trans (hv p hp))
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  ring_nf
  exact le_refl _

/-- **Denominator and houses of one column** `z^j (y°)^ν (f°)^μ` through degree `R`. -/
theorem denB_column {s r d Q R : ℕ} (hQ : 1 ≤ Q) (y : Fin s → E⟦X⟧) (fo : Fin r → E⟦X⟧)
    {H : ℝ} (hH : 1 ≤ H) (hy : ∀ σ, DenB Q 1 H 0 R (y σ)) (hf : ∀ ρ, DenB Q 1 H 0 R (fo ρ))
    (j : ℕ) (ν : Sym (Option (Fin s)) d) (μ : Expo r d) :
    DenB Q (2 * d) (((Q : ℝ) * H) ^ (2 * d)) (2 * d + r + 1) R
      (X ^ j * (ynu y ν * fmu fo μ)) := by
  have hH0 : 0 ≤ H := by linarith
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQH : (1 : ℝ) ≤ Q * H := by nlinarith
  refine denB_X_pow_mul (pow_nonneg (by linarith) _) j ?_
  set k1 := Multiset.card ((ν : Multiset (Option (Fin s))).filterMap id) with hk1
  have hc : k1 ≤ d := (card_filterMap_le id (ν : Multiset (Option (Fin s)))).trans_eq ν.2
  have h1 : DenB Q d (((Q : ℝ) * H) ^ d) d R (ynu y ν) := by
    have h := denB_lift (d - k1) (denB_mprod y hH0 hy ((ν : Multiset (Option (Fin s))).filterMap id))
    rw [← hk1, Nat.add_sub_cancel' hc] at h
    refine denB_mono ?_ hc (by positivity) h
    calc (Q : ℝ) ^ (d - k1) * H ^ k1 ≤ ((Q : ℝ) * H) ^ (d - k1) * ((Q : ℝ) * H) ^ k1 := by
          gcongr
          · nlinarith
          · nlinarith
      _ = ((Q : ℝ) * H) ^ d := by rw [← pow_add, Nat.sub_add_cancel hc]
  have h2 : DenB Q d (((Q : ℝ) * H) ^ d) (d + r) R (fmu fo μ) := by
    have h := denB_prod univ (fun ρ => fo ρ ^ (μ.1 ρ : ℕ)) (fun ρ => (μ.1 ρ : ℕ) * 1)
      (fun ρ => H ^ (μ.1 ρ : ℕ)) (fun ρ => (μ.1 ρ : ℕ) * (0 + 1)) (fun ρ => pow_nonneg hH0 _)
      (fun ρ _ => denB_pow hH0 (hf ρ) _)
    simp only [mul_one, zero_add] at h
    rw [prod_pow_eq_pow_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h
    set k2 := ∑ ρ, (μ.1 ρ : ℕ) with hk2
    have hc2 : k2 ≤ d := μ.2
    have h' := denB_lift (d - k2) h
    rw [Nat.add_sub_cancel' hc2] at h'
    refine denB_mono ?_ (by omega) (by positivity) h'
    calc (Q : ℝ) ^ (d - k2) * H ^ k2 ≤ ((Q : ℝ) * H) ^ (d - k2) * ((Q : ℝ) * H) ^ k2 := by
          gcongr
          · nlinarith
          · nlinarith
      _ = ((Q : ℝ) * H) ^ d := by rw [← pow_add, Nat.sub_add_cancel hc2]
  have h3 := denB_mul (by positivity) (by positivity) h1 h2
  have e1 : ((Q : ℝ) * H) ^ d * ((Q : ℝ) * H) ^ d = ((Q : ℝ) * H) ^ (2 * d) := by
    rw [← pow_add]; ring_nf
  have e2 : d + (d + r) + 1 = 2 * d + r + 1 := by ring
  have e3 : d + d = 2 * d := by ring
  rw [e1, e2, e3] at h3
  exact h3

end

end CandidateI.Thin.Arith
