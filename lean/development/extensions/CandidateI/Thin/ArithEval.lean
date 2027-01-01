import CandidateI.Thin.ArithSeries

/-!
# Lemma `thintransfer` (Article I-R9): `U(α) = P(α, ξ - τ(α))`

Printed (end of the proof of Lemma `thintransfer`): "`U(α) = P(α, ξ - τ(α))`, so
`QU(α) = R_0(ξ)V(ξ)`", where `U(z) = P(z, y°, f°)` and `ξ - τ(α) = (y°, f°)(α)` (the value
relation). Here `evalA φ α f = Σ_n φ(f_n) φ(α)^n` (the value at the place `φ` with
`‖φ α‖ = e^{-λ} < 1`) is multiplicative on series of polynomial growth (`PolyB`, Cauchy product),
so for `U = Σ_p v_p z^{j_p} ynu(y°, ν_p) fmu(f°, μ_p)`:
`evalA U = Σ_p v_p φ(α)^{j_p} Π_{σ ∈ ν_p} y°_σ(α) Π_ρ f°_ρ(α)^{μ_p(ρ)}` (`evalA_U`).
-/

set_option autoImplicit false
open Real Finset NumberField
open scoped PowerSeries
open PowerSeries (coeff X)
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section

variable {E : Type*} [Field E] {F : Type*} [NormedField F] [CompleteSpace F] (φ : E →+* F)

/-- The value of a series at the place: `Σ_n φ(f_n) φ(α)^n`. -/
def evalA (α : E) (f : E⟦X⟧) : F := ∑' n, φ (coeff n f) * φ α ^ n

variable {α : E} {lam : ℝ}

omit [CompleteSpace F] in
theorem summable_of_polyB (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {B : ℝ} {c : ℕ}
    {f : E⟦X⟧} (hf : PolyB φ B c f) : Summable fun n => ‖φ (coeff n f) * φ α ^ n‖ := by
  have hw := (summable_weight (c : ℝ) hlam).mul_left (B * 2 ^ c)
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hw
  have hB : 0 ≤ B := by
    have := (norm_nonneg _).trans (hf 0)
    have h2 : (0 : ℝ) < (2 + ((0 : ℕ) : ℝ)) ^ c := by positivity
    exact nonneg_of_mul_nonneg_left this h2
  rw [norm_mul, norm_pow, hα, ← Real.exp_nat_mul, Real.rpow_natCast]
  have h1 : (2 + (n : ℝ)) ^ c ≤ 2 ^ c * (1 + (n : ℝ)) ^ c := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) c
  calc ‖φ (coeff n f)‖ * exp (n * -lam) ≤ B * (2 + (n : ℝ)) ^ c * exp (n * -lam) :=
        mul_le_mul_of_nonneg_right (hf n) (exp_pos _).le
    _ ≤ B * (2 ^ c * (1 + (n : ℝ)) ^ c) * exp (n * -lam) := by gcongr
    _ = B * 2 ^ c * ((1 + (n : ℝ)) ^ c * exp (-lam * n)) := by ring_nf

theorem evalA_mul (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {B1 B2 : ℝ} {c1 c2 : ℕ}
    {f g : E⟦X⟧} (hf : PolyB φ B1 c1 f) (hg : PolyB φ B2 c2 g) :
    evalA φ α (f * g) = evalA φ α f * evalA φ α g := by
  unfold evalA
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_of_polyB φ hlam hα hf)
    (summable_of_polyB φ hlam hα hg)]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, map_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [map_mul, ← this, pow_add]
  ring

omit [CompleteSpace F] in
theorem evalA_one : evalA φ α (1 : E⟦X⟧) = 1 := by
  unfold evalA
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h => absurd h hn), map_zero, zero_mul]

omit [CompleteSpace F] in
theorem evalA_X_pow (j : ℕ) : evalA φ α (X ^ j : E⟦X⟧) = φ α ^ j := by
  unfold evalA
  rw [tsum_eq_single j]
  · simp [PowerSeries.coeff_X_pow]
  · intro n hn
    rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hn), map_zero, zero_mul]

omit [CompleteSpace F] in
theorem polyB_X_pow (j : ℕ) : PolyB φ 1 0 (X ^ j : E⟦X⟧) := by
  have h := polyB_X_pow_mul φ zero_le_one j (polyB_one φ)
  rwa [mul_one] at h

theorem evalA_pow (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {B : ℝ} {c : ℕ} {f : E⟦X⟧}
    (hB : 0 ≤ B) (hf : PolyB φ B c f) : ∀ k : ℕ, evalA φ α (f ^ k) = evalA φ α f ^ k
  | 0 => by rw [pow_zero, pow_zero, evalA_one]
  | k + 1 => by
    rw [pow_succ, pow_succ, evalA_mul φ hlam hα (polyB_pow φ hB hf k) hf,
      evalA_pow hlam hα hB hf k]

theorem evalA_prod (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {ι : Type*} (s : Finset ι)
    (f : ι → E⟦X⟧) (b : ι → ℝ) (e : ι → ℕ) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i ∈ s, PolyB φ (b i) (e i) (f i)) :
    evalA φ α (∏ i ∈ s, f i) = ∏ i ∈ s, evalA φ α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, prod_empty, evalA_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, evalA_mul φ hlam hα (h a (mem_insert_self a s))
      (polyB_prod φ s f b e hb fun i hi => h i (mem_insert_of_mem hi)),
      ih fun i hi => h i (mem_insert_of_mem hi)]

theorem evalA_mprod (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {ι : Type*} (T : ι → E⟦X⟧)
    {B : ℝ} {c : ℕ} (hB : 0 ≤ B) (hT : ∀ i, PolyB φ B c (T i)) :
    ∀ s : Multiset ι, evalA φ α (s.map T).prod = (s.map fun i => evalA φ α (T i)).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp [evalA_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      evalA_mul φ hlam hα (hT a) (polyB_mprod φ T hB hT s), ih]

theorem summable_of_polyB' (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {B : ℝ} {c : ℕ}
    {f : E⟦X⟧} (hf : PolyB φ B c f) : Summable fun n => φ (coeff n f) * φ α ^ n :=
  (summable_of_polyB φ hlam hα hf).of_norm

theorem evalA_sum_smul (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {Γ : Type*} (S : Finset Γ)
    (v : Γ → ℤ) (col : Γ → E⟦X⟧) (B : Γ → ℝ) (c : Γ → ℕ)
    (hcol : ∀ p ∈ S, PolyB φ (B p) (c p) (col p)) :
    evalA φ α (∑ p ∈ S, (v p : E) • col p) = ∑ p ∈ S, (v p : F) * evalA φ α (col p) := by
  unfold evalA
  have e : ∀ n, φ (coeff n (∑ p ∈ S, (v p : E) • col p)) * φ α ^ n =
      ∑ p ∈ S, (v p : F) * (φ (coeff n (col p)) * φ α ^ n) := by
    intro n
    rw [map_sum, map_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, map_mul, map_intCast]
    ring
  rw [tsum_congr e, Summable.tsum_finsetSum
    (fun p hp => (summable_of_polyB' φ hlam hα (hcol p hp)).mul_left _)]
  exact sum_congr rfl fun p _ => tsum_mul_left

/-- The value of one column: `φ(α)^j Π_{σ ∈ ν} y°_σ(α) Π_ρ f°_ρ(α)^{μ(ρ)}`. -/
def colVal {s r d : ℕ} (a : F) (yv : Fin s → F) (fv : Fin r → F) (j : ℕ)
    (ν : Sym (Option (Fin s)) d) (μ : Expo r d) : F :=
  a ^ j * ((((ν : Multiset (Option (Fin s))).filterMap id).map yv).prod *
    ∏ ρ, fv ρ ^ (μ.1 ρ : ℕ))

theorem evalA_column (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {s r d : ℕ}
    (y : Fin s → E⟦X⟧) (fo : Fin r → E⟦X⟧) {B : ℝ} {c : ℕ} (hB : 1 ≤ B)
    (hy : ∀ σ, PolyB φ B c (y σ)) (hf : ∀ ρ, PolyB φ B c (fo ρ)) (j : ℕ)
    (ν : Sym (Option (Fin s)) d) (μ : Expo r d) :
    evalA φ α (X ^ j * (ynu y ν * fmu fo μ)) =
      colVal (φ α) (fun σ => evalA φ α (y σ)) (fun ρ => evalA φ α (fo ρ)) j ν μ := by
  have hB0 : 0 ≤ B := by linarith
  have hyn : PolyB φ (B ^ Multiset.card (((ν : Multiset (Option (Fin s))).filterMap id)))
      (Multiset.card (((ν : Multiset (Option (Fin s))).filterMap id)) * (c + 1)) (ynu y ν) :=
    polyB_mprod φ y hB0 hy _
  have hfm : PolyB φ (∏ ρ, B ^ (μ.1 ρ : ℕ)) (∑ ρ, ((μ.1 ρ : ℕ) * (c + 1) + 1)) (fmu fo μ) :=
    polyB_prod φ univ (fun ρ => fo ρ ^ (μ.1 ρ : ℕ)) (fun ρ => B ^ (μ.1 ρ : ℕ))
      (fun ρ => (μ.1 ρ : ℕ) * (c + 1)) (fun ρ => pow_nonneg hB0 _)
      (fun ρ _ => polyB_pow φ hB0 (hf ρ) _)
  unfold colVal
  rw [evalA_mul φ hlam hα (polyB_X_pow φ j) (polyB_mul φ (pow_nonneg hB0 _)
    (prod_nonneg fun ρ _ => pow_nonneg hB0 _) hyn hfm), evalA_X_pow,
    evalA_mul φ hlam hα hyn hfm]
  congr 2
  · unfold ynu
    exact evalA_mprod φ hlam hα y hB0 hy _
  · unfold fmu
    rw [evalA_prod φ hlam hα univ _ _ _ (fun ρ => pow_nonneg hB0 _)
      (fun ρ _ => polyB_pow φ hB0 (hf ρ) _)]
    exact prod_congr rfl fun ρ _ => evalA_pow φ hlam hα hB0 (hf ρ) _

/-- **`U(α) = P(α, (y°, f°)(α))`** for `U = Σ_p v_p z^{j_p} ynu(y°, ν_p) fmu(f°, μ_p)`. -/
theorem evalA_U (hlam : 0 < lam) (hα : ‖φ α‖ = exp (-lam)) {s r d : ℕ}
    (y : Fin s → E⟦X⟧) (fo : Fin r → E⟦X⟧) {B : ℝ} {c : ℕ} (hB : 1 ≤ B)
    (hy : ∀ σ, PolyB φ B c (y σ)) (hf : ∀ ρ, PolyB φ B c (fo ρ)) {Γ : Type*} (S : Finset Γ)
    (j : Γ → ℕ) (ν : Γ → Sym (Option (Fin s)) d) (μ : Γ → Expo r d) (v : Γ → ℤ) :
    evalA φ α (∑ p ∈ S, (v p : E) • (X ^ j p * (ynu y (ν p) * fmu fo (μ p)))) =
      ∑ p ∈ S, (v p : F) * colVal (φ α) (fun σ => evalA φ α (y σ))
        (fun ρ => evalA φ α (fo ρ)) (j p) (ν p) (μ p) := by
  rw [evalA_sum_smul φ hlam hα S v _ (fun _ => B ^ (2 * d)) (fun _ => 2 * d * (c + 1) + r + 1)
    (fun p _ => polyB_column φ y fo hB hy hf (j p) (ν p) (μ p))]
  exact sum_congr rfl fun p _ => by rw [evalA_column φ hlam hα y fo hB hy hf]

end

end CandidateI.Thin.Arith
