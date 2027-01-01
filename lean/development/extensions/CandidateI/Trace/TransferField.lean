import CandidateI.Trace.TransferRange

/-!
# Lemma 6.2 (`transfer`) for every number field containing the data

In `TransferRange.transfer` the field `E` contains a finite set of constants that comes from the
estimates. Here `E` is any number field containing `α` and the data of the list, as printed: the
coefficients of the symbols and the values of the characters of the seeds `Θ_{k,χ}` that occur. The
margin and the bound `e ρ < λ / 2` use `e = [E : ℚ]`.

* `descend`: integrality and a bound for all conjugates of `c`, known in one subfield of `K`, hold
  in every subfield containing `c`, because its embeddings in `ℂ` extend to `K`.
* `value_mem`: the value at `α ∈ E` of a rational function whose Taylor coefficients lie in `E` lies
  in `E`: it is fixed by every automorphism of `K` over `E`.
* `pointTransfer`: the estimates are made in the field of the constants. The auxiliary coefficients
  and the evaluated truncations lie in `E`, so the same bounds hold there.
* `transfer`: the statement for `E`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto Finset Real NumberField
open scoped Classical

namespace CandidateI.Trace.TransferField

noncomputable section

/-! ### Elements of a subfield -/

section Descent
variable (E : IntermediateField ℚ K)

/-- An integral element `c ∈ E` with conjugates bounded by `A`, seen in any subfield `L`, has the
same bound in `E`. -/
theorem descend {L : IntermediateField ℚ K} {c : K} (hc : c ∈ E) {A : ℝ}
    (h : ∃ x : L, (x : K) = c ∧ IsIntegral ℤ x ∧ ∀ σ : L →ₐ[ℚ] ℂ, ‖σ x‖ ≤ A) :
    ∃ x : E, (x : K) = c ∧ IsIntegral ℤ x ∧ ∀ σ : E →ₐ[ℚ] ℂ, ‖σ x‖ ≤ A := by
  obtain ⟨x, hx, int, bd⟩ := h
  refine ⟨⟨c, hc⟩, rfl, ?_, fun σ => ?_⟩
  · have h1 : IsIntegral ℤ (algebraMap L K x) := int.algebraMap
    rw [show algebraMap L K x = algebraMap E K ⟨c, hc⟩ from hx] at h1
    exact isIntegral_algebraMap_iff.mp h1
  · obtain ⟨τ, hτ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := ℚ) (L := E)
      (M := ℂ) (E := K) σ
    have h2 : (τ.comp L.val) x = σ ⟨c, hc⟩ := by
      change τ (x : K) = _
      rw [hx, ← hτ]
      rfl
    rw [← h2]
    exact bd _

/-- The value at `α ∈ E` of the rational function `P / D` with Taylor coefficients in `E`. -/
theorem value_mem {α : K} (hα : α ∈ E) {τ : Series} (hτ : ∀ n, PowerSeries.coeff n τ ∈ E)
    {D P : Polynomial K} (eq : (D : Series) * τ = (P : Series)) (nz : D.eval α ≠ 0) :
    P.eval α / D.eval α ∈ E := by
  have closed : IsAlgClosure ℚ K := inferInstance
  have normal : Normal ℚ K := IsAlgClosure.normal ℚ K
  have galois : IsGalois ℚ K := ⟨⟩
  have key : P.eval α / D.eval α ∈ (⊥ : IntermediateField E K) := by
    refine (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ => ?_
    let s : K →+* K := (σ : K →ₐ[E] K)
    have fix : ∀ x ∈ E, s x = x := fun x hx => σ.commutes ⟨x, hx⟩
    have fixed : PowerSeries.map s τ = τ := by
      ext n
      rw [PowerSeries.coeff_map]
      exact congrArg _ (fix _ (hτ n))
    have e1 : ((D.map s : Polynomial K) : Series) * τ = ((P.map s : Polynomial K) : Series) := by
      have h := congrArg (PowerSeries.map s) eq
      rwa [map_mul, fixed, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe] at h
    have e2 : D.map s * P = D * P.map s := by
      apply Polynomial.coe_injective K
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← eq, ← e1]
      ring
    have ev : ∀ Q : Polynomial K, (Q.map s).eval α = s (Q.eval α) := fun Q => by
      have h : (Q.map s).eval (s α) = s (Q.eval α) := by rw [Polynomial.eval_map_apply]
      rwa [fix α hα] at h
    have e3 := congrArg (Polynomial.eval α) e2
    rw [Polynomial.eval_mul, Polynomial.eval_mul, ev, ev] at e3
    change s (P.eval α / D.eval α) = _
    rw [map_div₀, div_eq_div_iff ((map_ne_zero s).mpr nz) nz]
    linear_combination -e3
  obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp key
  rw [← hx]
  exact x.2

/-- A polynomial with coefficients in `E` maps a subring containing `E` to itself. -/
theorem aeval_mem {σ A : Type*} [CommRing A] [Algebra K A] (R : Subring A)
    (hR : ∀ x ∈ E, algebraMap K A x ∈ R) {g : σ → A} (hg : ∀ i, g i ∈ R) {p : MvPolynomial σ K}
    (hp : ∀ m, p.coeff m ∈ E) : MvPolynomial.aeval g p ∈ R := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact R.sum_mem fun d _ => R.mul_mem (hR _ (hp d)) (R.prod_mem fun i _ => R.pow_mem (hg i) _)

variable {I : Type} {l : List ℤ} {N d : ℕ}

/-- The auxiliary polynomials have integer coefficients. -/
theorem poly_coeff (s : Cells I l N d) (c : Fin N → ℤ) (m : Option I →₀ ℕ) :
    (s.poly c).coeff m ∈ E := by
  have h : s.poly c = MvPolynomial.map (algebraMap E K) (∑ i,
      MvPolynomial.rename some (MvPolynomial.monomial (s.ν i) (c i : E)) *
        MvPolynomial.X none ^ s.j i) := by
    simp [Cells.poly, candidateTerm, MvPolynomial.map_rename, MvPolynomial.map_monomial]
  rw [h, MvPolynomial.coeff_map]
  exact Subtype.coe_prop _

/-- The coefficients of the auxiliary series lie in `E`. -/
theorem series_coeff {f τ : I → Series} (hf : ∀ i n, PowerSeries.coeff n (f i) ∈ E)
    (hτ : ∀ i n, PowerSeries.coeff n (τ i) ∈ E) (s : Cells I l N d) (c : Fin N → ℤ) (n : ℕ) :
    PowerSeries.coeff n (MvPolynomial.aeval (formalInputs f τ) (s.poly c)) ∈ E := by
  let R : Subring Series := (PowerSeries.map (algebraMap E K)).range
  have mem : ∀ g : Series, (∀ n, PowerSeries.coeff n g ∈ E) → g ∈ R := fun g h =>
    ⟨PowerSeries.mk fun n => ⟨_, h n⟩, by
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      rfl⟩
  have h : MvPolynomial.aeval (formalInputs f τ) (s.poly c) ∈ R := by
    refine aeval_mem E R (fun x hx => mem _ fun n => ?_) ?_ (poly_coeff E s c)
    · rw [PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
      split_ifs
      exacts [hx, E.zero_mem]
    · rintro (_ | i)
      · refine mem _ fun n => ?_
        change PowerSeries.coeff n PowerSeries.X ∈ E
        rw [PowerSeries.coeff_X]
        split_ifs
        exacts [E.one_mem, E.zero_mem]
      · exact R.sub_mem (mem _ (hf i)) (mem _ (hτ i))
  obtain ⟨g, hg⟩ := h
  rw [← hg, PowerSeries.coeff_map]
  exact Subtype.coe_prop _

/-- The coefficients of the evaluated auxiliary polynomials lie in `E`. -/
theorem image_coeff {α : K} (hα : α ∈ E) {v : I → K} (hv : ∀ i, v i ∈ E) (s : Cells I l N d)
    (Q : ℕ) (c : Fin N → ℤ) (m : I →₀ ℕ) : (s.image (Q : K) α v c).coeff m ∈ E := by
  let R : Subring (MvPolynomial I K) := (MvPolynomial.map (algebraMap E K)).range
  have cm : ∀ x ∈ E, (MvPolynomial.C x : MvPolynomial I K) ∈ R := fun x hx =>
    ⟨MvPolynomial.C ⟨x, hx⟩, MvPolynomial.map_C _ _⟩
  have h : s.image (Q : K) α v c ∈ R := by
    change MvPolynomial.C (Q : K) * MvPolynomial.aeval (specialInputs α v) (s.poly c) ∈ R
    refine R.mul_mem (cm _ (natCast_mem E Q)) (aeval_mem E R cm ?_ (poly_coeff E s c))
    rintro (_ | i)
    · exact cm _ hα
    · exact R.sub_mem ⟨MvPolynomial.X i, MvPolynomial.map_X _ _⟩ (cm _ (hv i))
  obtain ⟨g, hg⟩ := h
  rw [← hg, MvPolynomial.coeff_map]
  exact Subtype.coe_prop _

end Descent

/-! ### The transfer over `E` -/

section Point
open MvPolynomial
variable {F : Type*} [NormedField F] [CompleteSpace F] {I : Type} [Fintype I]
    {S : Alphabet} {f : I → Series} {α : K} {y : I → F}

omit [Fintype I] in
/-- If the truncations have coefficients in `E`, so do the functions. -/
theorem function_coeff (E : IntermediateField ℚ K) (hs : PrimeSet S)
    (sol : ∀ i, SolutionOn S (f i)) (a : ∀ i, Effective.Data S (f i))
    (cuts : ∀ i H W n, 0 < W → PowerSeries.coeff n (Effective.cut hs (a i) H W) ∈ E)
    (i : I) (n : ℕ) : PowerSeries.coeff n (f i) ∈ E := by
  have h : PowerSeries.coeff n (f i - Effective.cut hs (a i) (n + 1) 1) = 0 := by
    by_contra ne
    obtain ⟨pos, t, -, -, le, dv⟩ := Effective.tail hs (a i) (sol i).2.1 (n + 1) one_pos n ne
    have := Nat.le_of_dvd pos dv
    omega
  rw [map_sub, sub_eq_zero] at h
  rw [h]
  exact cuts i _ _ n one_pos

/-- The lower bound at one scale (`ScaleRange.pointTransfer`) for every number field `E` that
contains `α` and the coefficients of the truncations. -/
theorem pointTransfer (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (φ : K →+* F)
    (lt : ‖φ α‖ < 1) (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i))
    (a : ∀ i, Effective.Data S (f i)) (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (cuts : ∀ i H W n, 0 < W → PowerSeries.coeff n (Effective.cut hs (a i) H W) ∈ E) :
    ∃ (ctl : Effective.CutControl hs a) (Z : ℝ), ctl.L = E ∧ 1 ≤ Z ∧
      ∀ d T : ℕ, 0 < T → ∃ M₀ : ℕ, ∀ J : ℕ, GapOrder f d J → ∀ M ≥ M₀, ∀ H : ℕ,
        H ≤ 4 ^ (T * M) → ∀ (R : MvPolynomial I K)
        (b : ScaleRange.ScaleBudget E φ α y R ctl Z d J H M),
        R ≠ 0 → exp (-(b.p.rate J * H)) ≤ ‖eval₂Hom φ y R‖ := by
  obtain ⟨u, C, bd⟩ := ScaleRange.commonAtPlace φ hs a lt
  obtain ⟨v, pick⟩ := Effective.chooseControl hs sol a
  obtain ⟨w, k⟩ := ScaleRange.prepareColumns hs φ lt a
  let L : IntermediateField ℚ K := IntermediateField.adjoin ℚ ((v ∪ w : Constants) : Set K)
  have fin : FiniteDimensional ℚ L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have number : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fin }
  have sub : ((v ∪ w : Constants) : Set K) ⊆ L := IntermediateField.subset_adjoin _ _
  obtain ⟨c₁, -⟩ := pick L fun _ h => sub (mem_union_left _ h)
  obtain ⟨Z, p, make⟩ := k L fun _ h => sub (mem_union_right _ h)
  have coeffs := function_coeff E hs sol a cuts
  let ctl : Effective.CutControl hs a :=
    ⟨E, inferInstance, c₁.D, c₁.k, c₁.B, c₁.pos, c₁.base, by
      intro H M pm l N d s c A ca t n hn
      refine descend E ?_ (c₁.house H M pm s c A ca t n hn)
      exact E.mul_mem (pow_mem (natCast_mem E _) _) (series_coeff E coeffs
        (fun i n => cuts i H (M ^ (Fintype.card S + 2)) n (pow_pos pm _)) s c n)⟩
  refine ⟨ctl, Z, rfl, p, ?_⟩
  intro d T pt
  obtain ⟨m, cut⟩ := make d T pt
  refine ⟨C * T ^ Fintype.card S * d + m + 1, ?_⟩
  intro J ord M hm H top R b₀ nz
  have pm : 0 < M := by omega
  obtain ⟨q₁⟩ := cut M (by omega) H b₀.gap top
  let q : Cleared E (Effective.sectionCut hs a H M) α H d (Z ^ H) :=
    ⟨q₁.D, q₁.P, q₁.eq, q₁.regular, q₁.Q, q₁.pos, q₁.price, by
      intro l N ran s i j
      exact descend E (image_coeff E hα (fun i => value_mem E hα
        (fun n => cuts i _ _ n (pow_pos pm _)) (q₁.eq i) q₁.regular) s _ _ j)
        (q₁.columns ran s i j)⟩
  obtain ⟨b, r₀⟩ := ScaleRange.makeHouseScale sol lt vals pm p q b₀
  rw [← r₀]
  obtain ⟨n, l, ⟨r⟩⟩ := bd T M H pt pm b.gap.le top
  have fit : n * d ≤ H := ScaleRange.room pm l (by omega)
  obtain ⟨x, e₁⟩ := ScaleRange.fromHouses E b
  obtain ⟨z, g⟩ := ScaleRange.cutArithmetic x.cut pm
    ⟨r.D, r.N, n, r.zero, r.degree, r.numerators, r.equation, fit⟩
  have rate : z.p.rate J = b.p.rate J := g.trans e₁
  rw [← rate]
  exact arithmeticTransfer ord nz z

/-- The bound at integer scales (`TransferRange.bound_of_order`) for every number field `E` that
contains `α` and the coefficients of the truncations. -/
theorem bound_of_order (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (φ : K →+* F) {r : ℝ}
    (pos : 0 < r) (norm : ‖φ α‖ = exp (-r))
    (vals : ∀ i, HasSum (placeTerm φ (φ α) (f i)) (y i)) (a : ∀ i, Effective.Data S (f i))
    (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (cuts : ∀ i H W n, 0 < W → PowerSeries.coeff n (Effective.cut hs (a i) H W) ∈ E) :
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ E η →
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ρ : ℝ, 0 ≤ ρ → (Module.finrank ℚ E : ℝ) * ρ < r / 2 →
    ∀ d C_d : ℕ, TransferRange.OrderBound f d C_d → ∀ J : ℕ, 3 * C_d + 1 ≤ J → ∀ u ≤ d, ∀ c : ℝ,
      (Module.finrank ℚ E : ℝ) * (C₀ + 2) * (1 - (dimAt I (d - u) : ℝ) / dimAt I d) < ρ * c →
      ∃ k C : ℝ, 1 ≤ k ∧ 0 < C ∧ ∀ T : ℕ, 0 < T → ∃ M₁ : ℕ,
        Bound51 E φ y u k C (ScaleRange.Available hs a d J T M₁ c) := by
  have lt : ‖φ α‖ < 1 := by rw [norm, exp_lt_one_iff]; linarith
  intro η kind ext
  obtain ⟨ctl, Z, eq, pz, all⟩ := pointTransfer hs sol φ lt vals a E hα cuts
  refine ⟨log Z + r / 2, add_nonneg (log_nonneg pz) (by linarith), ?_⟩
  intro ρ pr gap d C_d ob J hj u du c margin0
  have fr : (1 : ℝ) ≤ Module.finrank ℚ E := by exact_mod_cast Module.finrank_pos
  have hρ : ρ ≤ r / 2 := by nlinarith
  have margin : (Module.finrank ℚ E : ℝ) * (priceRate Z ρ + 2) *
      (1 - (dimAt I (d - u) : ℝ) / dimAt I d) < ρ * c := by
    refine lt_of_le_of_lt ?_ margin0
    apply mul_le_mul_of_nonneg_right _ (TransferPrinted.frac_nonneg du)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    unfold priceRate
    linarith
  obtain ⟨k, C, pk, pc, all'⟩ :=
    ScaleRange.scaleBudgetOfMargin E ctl eq pz pr pos kind ext norm y gap du J margin
  refine ⟨k, C + 1, pk, by linarith, fun T pt => ?_⟩
  obtain ⟨M₀, j⟩ := all d T pt
  obtain ⟨m, budget⟩ := all' T pt
  refine ⟨M₀ + m, ?_⟩
  rintro H ⟨M, hm, gh, hi, l, ran, nd, density, ⟨sh⟩⟩ R nz deg h ph big house
  obtain ⟨b, rate⟩ := budget M (by omega) H gh hi l ran nd density sh R deg h ph big house
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
    (rate.trans (show C ≤ C + 1 by linarith)) (Nat.cast_nonneg H))))
    (j J (TransferRange.gapOrder_of_bound ob hj) M (by omega) H hi R b nz)

end Point

/-! ### The data of the list -/

section Data

/-- The coefficients of a seed are integers times values of its character. -/
theorem seed_coeff (E : IntermediateField ℚ K) (o : Option ArticleI.Label)
    (h : ∀ a, o = some a → ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E) (m : ℕ) :
    PowerSeries.coeff m (basisSeed o) ∈ E := by
  rw [basisSeed, seed, PowerSeries.coeff_mk]
  split_ifs
  · exact E.zero_mem
  cases o with
  | none =>
    change (if m = 1 then (1 : K) else 0) ∈ E
    split_ifs
    exacts [E.one_mem, E.zero_mem]
  | some a =>
    rw [seedSequence, labelValue]
    exact E.mul_mem (pow_mem (natCast_mem E m) _) (h a rfl m)

variable {S : Alphabet} {L : Labels} {I : Type}

/-- The coefficients of the truncations lie in every field containing the coefficients of the
symbols and the values of the characters of the seeds that occur. -/
theorem cut_coeff (hS : PrimeSet S) (B : I → L → RowRing S) (E : IntermediateField ℚ K)
    (hB : ∀ i j b, MvPowerSeries.coeff b (B i j) ∈ E)
    (hχ : ∀ (j : L) (a : ArticleI.Label), j.val = some a → (∃ i, B i j ≠ 0) →
      ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E)
    (i : I) (H W n : ℕ) (hW : 0 < W) :
    PowerSeries.coeff n (expression S L fun j => inversePrefix hS H W (B i j)) ∈ E := by
  rw [expression, map_sum]
  refine E.sum_mem fun j _ => ?_
  by_cases z : B i j = 0
  · have e : inversePrefix hS H W (B i j) = 0 := by
      ext b
      rw [prefixCoefficient hS H hW, z]
      simp
    rw [e]
    simp only [applyOp, MvPolynomial.support_zero, sum_empty, map_zero]
    exact E.zero_mem
  · rw [applyOp, map_sum]
    refine E.sum_mem fun b _ => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul, prefixCoefficient hS H hW]
    refine E.mul_mem ?_ ?_
    · split_ifs
      exacts [hB i j b, E.zero_mem]
    · rw [V, PowerSeries.coeff_mk]
      split_ifs
      exacts [seed_coeff E j.val (fun a h => hχ j a h ⟨i, z⟩) _, E.zero_mem]

/-- `TransferRange.data_of_symbols` with the truncations in terms of the symbols. -/
theorem data_of_symbols (hS : PrimeSet S) [Fintype I] (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j)) :
    ∃ a : ∀ i, Effective.Data S (I4Base.Operators.action hS (B i)),
      (∀ t, Effective.support a t ↔ FacePrinted.PrintedSupport B t) ∧
      ∀ i H W, Effective.cut hS (a i) H W =
        expression S L fun j => inversePrefix hS H W (B i j) := by
  obtain ⟨D, N, one, h⟩ := I4Base.Operators.commonVector B reg
  exact ⟨fun i => ⟨L, D, by rw [one]; exact one_ne_zero, N i,
    I4Base.Operators.action_clear hS (B i) D (N i) (h i), B i, h i⟩, fun t => Iff.rfl,
    fun i H W => rfl⟩

end Data

/-! ### The printed statement -/

section Printed
open MvPolynomial

/-- **Lemma 6.2 (`transfer`), printed form.** `B` are the symbols of the list. `E` is any number
field containing `α` (`hα`) and the data of the list: the coefficients of the symbols (`hB`) and the
values of the characters of the seeds that occur in them (`hχ`). No other condition is imposed on
`E`, and `e = [E : ℚ]` in `e ρ < λ / 2` and in the margin.

The data of the list include the seeds `Θ_{k,χ}`: if `χ` has conductor `5` and order `4`, the
function with symbol `1 / (1 - X_2)` at `Θ_{0,χ}` has third coefficient `χ(3) = ± i`, although its
symbol is rational. For the seed `z` and for the trivial character `hχ` holds for every `E`.

The rest is as in `TransferRange.transfer`: `Extension φ E η` says that `‖φ ·‖` is the absolute
value of `K` at an archimedean (`η = 1`) or finite (`η = 0`) place; `C` is chosen before `ρ`, `d`,
`u`, `J`, `c₀`; `C_d` is any constant of Theorem 5.1 for the list in degree `d`; `J > 4 (C_d + 1)`
is real; `A` is any real number, `M₀` depends on it, and `K₁`, `K₂` do not.

Difference: the printed scales have `log H ≍ M`. Here only the upper bound `log H ≤ A M` is
assumed, with `H > M²` in place of the lower bound.
Uses: none. -/
theorem transfer {S : Alphabet} (hS : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (hB : ∀ i j b, MvPowerSeries.coeff b (B i j) ∈ E)
    (hχ : ∀ (j : L) (a : ArticleI.Label), j.val = some a → (∃ i, B i j ≠ 0) →
      ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E) :
    ∀ η : ℝ, η = 0 ∨ η = 1 → Extension φ E η →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ : ℝ, 0 < ρ → (Module.finrank ℚ E : ℝ) * ρ < -log ‖φ α‖ / 2 →
    ∀ d u : ℕ, 1 ≤ u → u ≤ d →
    ∀ C_d : ℕ, TransferRange.OrderBound (fun i => I4Base.Operators.action hS (B i)) d C_d →
    ∀ J : ℝ, 4 * ((C_d : ℝ) + 1) < J → ∀ c₀ : ℝ, 0 < c₀ →
    0 < ρ * c₀ - (Module.finrank ℚ E : ℝ) * (C + 2) *
      (1 - (dimAt I (d - u) : ℝ) / dimAt I d) →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ A : ℝ, ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ H : ℝ,
      (M : ℝ) ^ 2 < H → H ≤ exp (A * M) →
      TransferRange.SeparatedShifts S (FacePrinted.PrintedSupport B) d M J c₀ H →
      ∀ R : MvPolynomial I (𝓞 E), R ≠ 0 → R.totalDegree ≤ u → K₁ * Thin.Final.ell R ≤ H →
        exp (-(K₂ * H)) ≤
          ‖Thin.Final.evalInt φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) R‖ := by
  have npos : 0 < ‖φ α‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr nz)
  have pos : 0 < -log ‖φ α‖ := neg_pos.mpr (log_neg npos lt)
  have sol := I4Base.Operators.solutions hS B reg
  obtain ⟨a, sup, form⟩ := data_of_symbols hS B reg
  intro η kind ext
  obtain ⟨C, pC, hC⟩ := bound_of_order hS sol φ pos (by rw [neg_neg, exp_log npos])
    (hasValues51 hS sol φ lt) a E hα (fun i H W n hW => by
      rw [form]
      exact cut_coeff hS B E hB hχ i H W n hW) η kind ext
  refine ⟨C, pC, ?_⟩
  intro ρ pρ gap d u _ du C_d ob J hJ c₀ pc₀ margin
  set e : ℝ := (Module.finrank ℚ E : ℝ) * (C + 2) *
    (1 - (dimAt I (d - u) : ℝ) / dimAt I d) with he
  have e0 : 0 ≤ e := by
    apply mul_nonneg (by positivity) (TransferPrinted.frac_nonneg du)
  -- the integer below `J`
  obtain ⟨J', hJ1, hJ2⟩ : ∃ J' : ℕ, (J' : ℝ) < J ∧ J ≤ J' + 1 := by
    have pJ : 0 < J := lt_trans (by positivity) hJ
    have h1 : 0 < ⌈J⌉₊ := Nat.ceil_pos.mpr pJ
    refine ⟨⌈J⌉₊ - 1, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.ceil_lt_add_one pJ.le]
    · rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith [Nat.le_ceil J]
  have hJ3 : 3 * C_d + 1 ≤ J' := by
    have h1 : (4 * (C_d + 1) : ℕ) < J' + 1 := by
      have : (4 : ℝ) * ((C_d : ℝ) + 1) < J' + 1 := hJ.trans_le hJ2
      exact_mod_cast this
    omega
  -- the smaller density
  set c : ℝ := (c₀ + e / ρ) / 2 with hc
  have ec : e / ρ < c₀ := by
    rw [div_lt_iff₀ pρ]
    linarith
  have cc : c < c₀ := by rw [hc]; linarith
  have c0 : 0 ≤ c := by
    have : 0 ≤ e / ρ := div_nonneg e0 pρ.le
    rw [hc]
    linarith
  have margin' : e < ρ * c := by
    have h1 : e / ρ < c := by rw [hc]; linarith
    rw [div_lt_iff₀ pρ] at h1
    linarith
  obtain ⟨k, C₂, pk, pC₂, all⟩ := hC ρ pρ.le gap d C_d ob J' hJ3 u du c margin'
  refine ⟨k, 2 * C₂, by linarith, by linarith, fun A => ?_⟩
  obtain ⟨M₁, bd⟩ := all (⌈A⌉₊ + 1) (Nat.succ_pos _)
  refine ⟨M₁ + 1 + ⌈(J' : ℝ) / (J - J')⌉₊ + ⌈c / (c₀ - c)⌉₊, ?_⟩
  intro M hM H low top' ⟨T, ran, dens, sep⟩ R Rne Rdeg big
  have top : H ≤ 4 ^ ((⌈A⌉₊ + 1) * M) := top'.trans (TransferRange.exp_le_four_pow A M)
  have pm : 0 < M := by omega
  have pm' : (1 : ℝ) ≤ M := by exact_mod_cast pm
  have MH : (M : ℝ) ≤ H := by nlinarith
  have pH : 0 < H := by linarith
  have room : (J' : ℝ) * (H + 1) ≤ J * H := by
    have h1 : (J' : ℝ) / (J - J') ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    have h2 := (div_le_iff₀ (sub_pos.mpr hJ1)).mp (h1.trans MH)
    nlinarith
  have thin : c * (H + 1) ≤ c₀ * H := by
    have h1 : c / (c₀ - c) ≤ M := (Nat.le_ceil _).trans (by exact_mod_cast (by omega))
    have h2 := (div_le_iff₀ (sub_pos.mpr cc)).mp (h1.trans MH)
    nlinarith
  have hH1 : (⌈H⌉₊ : ℝ) ≤ H + 1 := (Nat.ceil_lt_add_one pH.le).le
  have hH2 : H ≤ (⌈H⌉₊ : ℝ) := Nat.le_ceil H
  have incl := TransferRange.multipleSet_subset (S := S) (supported := Effective.support a) pm
    pH.le room
  have incl' : TransferRange.multiples S (Effective.support a) M J H ⊆
      TransferRange.multiples S (FacePrinted.PrintedSupport B) M J H := by
    rintro n ⟨pn, hn, t, ht, hl, dv⟩
    exact ⟨pn, hn, t, (sup t).mp ht, hl, dv⟩
  have sums := ShiftsPrinted.sumsAtMost_mono (incl.trans incl') d
  have av : ScaleRange.Available hS a d J' (⌈A⌉₊ + 1) M₁ c ⌈H⌉₊ := by
    refine ⟨M, by omega, ?_, Nat.ceil_le.mpr (by exact_mod_cast top), T.toList, ?_,
      T.nodup_toList, ?_, ⟨Effective.fromSeparation hS sol a pm ?_⟩⟩
    · have : ((M ^ 2 : ℕ) : ℝ) < (⌈H⌉₊ : ℝ) := by
        push_cast
        exact low.trans_le hH2
      exact_mod_cast this
    · intro j hj
      obtain ⟨h0, h1⟩ := ran j (mem_toList.mp hj)
      refine ⟨h0, ?_⟩
      have : (j : ℝ) ≤ ((⌈H⌉₊ : ℤ) : ℝ) := by
        push_cast
        exact h1.trans hH2
      exact_mod_cast this
    · rw [length_toList]
      have hG : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
      have h1 := (div_le_iff₀ hG).mp dens
      push_cast
      calc c * (⌈H⌉₊ : ℝ) ≤ c * (H + 1) := mul_le_mul_of_nonneg_left hH1 c0
        _ ≤ c₀ * H := thin
        _ ≤ (M : ℝ) ^ 2 * T.card := by linarith
    · intro _
      rintro x ⟨j, hj, t, ht, rfl⟩ z ⟨j', hj', t', ht', rfl⟩ lt'
      have h1 := sep ((j + t : ℕ) : ℤ) ((j' + t' : ℕ) : ℤ)
        ⟨j, mem_toList.mp hj, t, sums ht, by push_cast; ring⟩
        ⟨j', mem_toList.mp hj', t', sums ht', by push_cast; ring⟩ (by exact_mod_cast lt'.ne)
      have h2 : ((j + t : ℕ) : ℝ) < ((j' + t' : ℕ) : ℝ) := by exact_mod_cast lt'
      rw [Int.cast_natCast, Int.cast_natCast, abs_sub_comm, abs_of_pos (sub_pos.mpr h2)] at h1
      have h3 : ((j + t + M ^ 2 : ℕ) : ℝ) < ((j' + t' : ℕ) : ℝ) := by
        push_cast at h1 ⊢
        linarith
      exact_mod_cast h3
  -- the polynomial over `K`
  let ι : 𝓞 E →+* K := (algebraMap E K).comp (algebraMap (𝓞 E) E)
  have inj : Function.Injective ι :=
    (algebraMap E K).injective.comp RingOfIntegers.coe_injective
  let P : MvPolynomial I K := MvPolynomial.map ι R
  have Pne : P ≠ 0 := fun z => Rne (MvPolynomial.map_injective _ inj (z.trans (map_zero _).symm))
  have Pdeg : P.totalDegree ≤ u := by
    have e1 : P.totalDegree = R.totalDegree := by
      unfold totalDegree
      rw [support_map_of_injective _ inj]
    rw [e1]
    exact Rdeg
  have house : IntegralHouse E P (exp (Thin.Final.ell R)) := by
    intro j
    refine ⟨(R.coeff j : E), ?_, RingOfIntegers.isIntegral_coe _, fun σ => ?_⟩
    · simp only [P, MvPolynomial.coeff_map]
      rfl
    · exact (norm_embedding_le_house _ σ.toRingHom).trans (Thin.Final.house_le_ell R j)
  have z := bd ⌈H⌉₊ av P Pne Pdeg _ (Thin.Final.ell_nonneg R) (big.trans hH2) house
  have ev : Thin.Final.evalInt φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) R =
      eval₂Hom φ (values51 φ α fun i => I4Base.Operators.action hS (B i)) P := by
    simp only [P, Thin.Final.evalInt, eval₂Hom_map_hom]
    rfl
  rw [ev]
  refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) z
  calc C₂ * (⌈H⌉₊ : ℝ) ≤ C₂ * (2 * H) :=
        mul_le_mul_of_nonneg_left (by linarith) pC₂.le
    _ = 2 * C₂ * H := by ring

end Printed

end

end CandidateI.Trace.TransferField
