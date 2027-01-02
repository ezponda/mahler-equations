import CandidateI.Thin.FinalScale
import CandidateI.Thin.FinalConst
import CandidateI.Thin.FinalBasis

/-!
# Theorem `thin` of Article I: the input from Lemma `thintransfer` and the bounds for the
adapted list

Article I, `papers/I/thin.tex`, Lemma `thintransfer` (Lemma 9.13) and "Proof of Theorem `thin`".

* `TransferBound` is the conclusion of Lemma `thintransfer` for one adapted list, one point and
  place, one degree `u` and one field `E` (with `c` the constant of the paragraph "The share of
  `p` in `𝐲`", `N` the number of families, `K_d` the constant of the table of choices): for every
  admissible choice of the families (`FamChoice`) and of `σ > 0` there are `H₀` and `C₂` such
  that, for every integer `H ≥ H₀` at which every family satisfies (NR) and every nonconstant
  `R₀ ∈ 𝓞_E[Y]` of degree at most `u` with `H ≥ K_d ℓ(R₀)`, `|R₀(ξ)|_v ≥ exp(-C₂ H)`.
* `TransferBoundHypothesis` asserts this for every adapted list with finite trace (the choices
  of the first four stages of the table): it is the only input that is not proved here. It does
  not mention the theorem.
* `AdaptedBound`: the lower bound for all nonzero `R₀`, with exponent `s`. `adapted_c`
  (from the scales of (c), without Lemma `ev`) and `adapted_b` (from the scales of (b), with
  Lemma `ev`).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators MvPolynomial Finset NumberField
open scoped Classical

namespace CandidateI.Thin.Final
noncomputable section

/-- `R₀(ξ)` for `R₀` with coefficients in `𝓞_E`, `E ⊂ K`, at the realization `φ`. -/
def evalInt {F : Type} [NormedField F] (φ : K →+* F) {E : IntermediateField ℚ K} [NumberField E]
    {J : Type} (ξ : J → F) (R₀ : MvPolynomial J (𝓞 E)) : F :=
  eval₂Hom ((φ.comp (algebraMap E K)).comp (algebraMap (𝓞 E) E)) ξ R₀

/-- The conclusion of Lemma `thintransfer` for given data and choices of the first stages. -/
def TransferBound {S : Alphabet} (T : Set ℕ) (pS : S) {g : ℕ} (xt : Fin g → S → ℝ)
    (c : ℝ) (N : ℕ) (Kd : ℝ) {F : Type} [NormedField F] (φ : K →+* F) {J : Type} (ξ : J → F)
    (u : ℕ) (E : IntermediateField ℚ K) [NumberField E] : Prop :=
  ∀ τ ν κ : ℕ → ℝ, Fam.FamChoice S T pS xt c N τ ν κ → ∀ σ : ℝ, 0 < σ →
    ∃ H₀ C₂ : ℝ, ∀ H : ℕ, H₀ ≤ H →
      (∀ j : Fin N, NRAt σ (H : ℝ) (fun i =>
        Fam.Dfun S (Fam.bprime S pS xt (ν j) (τ j) (κ j) i) (Real.log (H : ℝ)))) →
      ∀ R₀ : MvPolynomial J (𝓞 E), 0 < R₀.totalDegree → R₀.totalDegree ≤ u →
        Kd * ell R₀ ≤ H → Real.exp (-(C₂ * H)) ≤ ‖evalInt φ ξ R₀‖

/-- **Named hypothesis**: the conclusion of Lemma `thintransfer` (Lemma 9.13 of Article I) for
every adapted list with finite trace at `p`, every contracting place of every nonzero algebraic
point, every degree and every number field `E₀` (for some field `E ⊃ E₀` containing the data). -/
def TransferBoundHypothesis : Prop :=
  ∀ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (a r : ℕ) (B : Fin a ⊕ Fin r → L → RowRing S)
    (p : ℕ) (hp : p ∈ S), 0 < a + r → Adapted hs p B →
  ∀ (g : ℕ) (xt : Fin g → S → ℝ),
    Fam.limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt →
  ∀ (E₁ : Type) [Field E₁] [NumberField E₁] (v : I4Descenso.Place E₁)
    (φ : K →+* I4Descenso.evaluationField v) (α : K), α ≠ 0 → ‖φ α‖ < 1 →
  ∀ (u : ℕ), 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E), E₀ ≤ E ∧
      ∃ (c : ℝ) (N : ℕ) (Kd : ℝ), 0 < c ∧ c ≤ 1 / 2 ∧ 0 ≤ Kd ∧
        TransferBound (listSupport B) ⟨p, hp⟩ xt c N Kd φ
          (values51 φ α fun j => action hs (B j)) u E

/-- The lower bound for all nonzero integral polynomials at a point `ξ`, with exponent `s`. -/
def AdaptedBound {F : Type} [NormedField F] (φ : K →+* F) {J : Type} (ξ : J → F) (s : ℝ) :
    Prop :=
  ∀ (u : ℕ), 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E), E₀ ≤ E ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ R₀ : MvPolynomial J (𝓞 E), R₀ ≠ 0 → R₀.totalDegree ≤ u →
        Real.exp (-(C * (1 + ell R₀) ^ s)) ≤ ‖evalInt φ ξ R₀‖

/-- The constant case, in the form of `AdaptedBound`. -/
theorem constant_case {E₁ : Type} [Field E₁] [NumberField E₁] (v : I4Descenso.Place E₁)
    (φ : K →+* I4Descenso.evaluationField v) (E : IntermediateField ℚ K) [NumberField E] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Type} (ξ : J → I4Descenso.evaluationField v) (s : ℝ), 1 ≤ s →
      ∀ R₀ : MvPolynomial J (𝓞 E), R₀ ≠ 0 → R₀.totalDegree = 0 →
        Real.exp (-(C * (1 + ell R₀) ^ s)) ≤ ‖evalInt φ ξ R₀‖ := by
  obtain ⟨C, hC, h⟩ := constant_bound E v φ
  refine ⟨C, hC, fun {J} ξ s hs R₀ ne deg => ?_⟩
  have eq := totalDegree_eq_zero_iff_eq_C.mp deg
  have cne : R₀.coeff 0 ≠ 0 := by
    intro z
    rw [z, map_zero] at eq
    exact ne eq
  have l0 := ell_nonneg R₀
  have b := h (R₀.coeff 0) cne (Real.exp (ell R₀)) (Real.one_le_exp l0) (house_le_ell R₀ 0)
  rw [Real.log_exp] at b
  have ev : evalInt φ ξ R₀ = φ (((R₀.coeff 0 : 𝓞 E) : E) : K) := by
    conv_lhs => rw [eq]
    simp only [evalInt, eval₂Hom_C]
    rfl
  rw [ev]
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hC))) b
  calc ell R₀ ≤ 1 + ell R₀ := by linarith
    _ = (1 + ell R₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 + ell R₀) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs

/-- The reduction common to (b) and (c): it suffices to have, for every field `E`, the bound for
nonconstant polynomials. -/
theorem bound_of_nonconstant {E₁ : Type} [Field E₁] [NumberField E₁] (v : I4Descenso.Place E₁)
    (φ : K →+* I4Descenso.evaluationField v) {J : Type} (ξ : J → I4Descenso.evaluationField v)
    {s : ℝ} (hs : 1 ≤ s)
    (h : ∀ (u : ℕ), 1 ≤ u → ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
      ∃ (E : IntermediateField ℚ K) (_ : NumberField E), E₀ ≤ E ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ R₀ : MvPolynomial J (𝓞 E), 0 < R₀.totalDegree → R₀.totalDegree ≤ u →
          Real.exp (-(C * (1 + ell R₀) ^ s)) ≤ ‖evalInt φ ξ R₀‖) :
    AdaptedBound φ ξ s := by
  intro u hu E₀ _
  obtain ⟨E, nf, le, C, hC, b⟩ := h u hu E₀
  obtain ⟨C', hC', b'⟩ := constant_case v φ E
  refine ⟨E, nf, le, C + C', by linarith, fun R₀ ne deg => ?_⟩
  have pos : 0 ≤ (1 + ell R₀) ^ s := Real.rpow_nonneg (by linarith [ell_nonneg R₀]) _
  rcases Nat.eq_zero_or_pos R₀.totalDegree with z | z
  · refine le_trans (Real.exp_le_exp.mpr ?_) (b' ξ s hs R₀ ne z)
    nlinarith [mul_nonneg hC pos]
  · refine le_trans (Real.exp_le_exp.mpr ?_) (b R₀ z deg)
    nlinarith [mul_nonneg hC' pos]

section Adapted
variable {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
  {B : Fin a ⊕ Fin r → L → RowRing S} {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B)
  (fin : (Fam.limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0}).Finite)
  {E₁ : Type} [Field E₁] [NumberField E₁] (v : I4Descenso.Place E₁)
  (φ : K →+* I4Descenso.evaluationField v) {α : K} (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
  (transfer : TransferBoundHypothesis)

/-- A polynomial in no variables is constant. -/
theorem degree_empty {a r : ℕ} (h : ¬ 0 < a + r) {R : Type} [CommRing R]
    (P : MvPolynomial (Fin a ⊕ Fin r) R) : ¬ 0 < P.totalDegree := by
  have e : IsEmpty (Fin a ⊕ Fin r) := by
    have ha : a = 0 := by omega
    have hr : r = 0 := by omega
    subst ha hr
    infer_instance
  rw [eq_C_of_isEmpty P, totalDegree_C]
  exact lt_irrefl 0

include ad fin nz lt transfer in
/-- **The bound of (b)** for the adapted list, conditional on Lemma `ev`. -/
theorem adapted_b (hev : MinimalSumsHypothesis S) :
    AdaptedBound φ (values51 φ α fun j => action hs (B j)) 1 := by
  refine bound_of_nonconstant v φ _ le_rfl fun u hu E₀ _ => ?_
  by_cases pos : 0 < a + r
  swap
  · exact ⟨E₀, inferInstance, le_rfl, 0, le_rfl, fun R₀ d _ => absurd d (degree_empty pos R₀)⟩
  obtain ⟨g, xt, hxt⟩ : ∃ (g : ℕ) (xt : Fin g → S → ℝ),
      Fam.limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt := by
    obtain ⟨g, f, -, hf⟩ := fin.fin_param
    exact ⟨g, f, hf.symm⟩
  obtain ⟨E, nf, le, c, N, Kd, hc0, hc, hK, h⟩ :=
    transfer S hs L a r B p hp pos ad g xt hxt E₁ v φ α nz lt u hu E₀
  have sm := listSupport_smooth hs B
  obtain ⟨τ, ν, κ, σ, hF, hσ, H₁, hNR⟩ := scales_b S hs sm ⟨p, hp⟩ xt hxt hev hc0 hc N
  obtain ⟨H₀, C₂, bd⟩ := h τ ν κ hF σ hσ
  let H₂ := max 0 (max H₀ H₁)
  have h20 : 0 ≤ H₂ := le_max_left _ _
  refine ⟨E, nf, le, max C₂ 0 * (H₂ + Kd + 1),
    mul_nonneg (le_max_right _ _) (by linarith), fun R₀ d du => ?_⟩
  have l0 := ell_nonneg R₀
  let X := max H₂ (Kd * ell R₀)
  have hX : 0 ≤ X := h20.trans (le_max_left _ _)
  have cX : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have c1 : H₂ ≤ (⌈X⌉₊ : ℝ) := (le_max_left _ _).trans cX
  have key := bd ⌈X⌉₊ (((le_max_left _ _).trans (le_max_right _ _)).trans c1)
    (hNR _ (((le_max_right _ _).trans (le_max_right _ _)).trans c1)) R₀ d du
    ((le_max_right _ _).trans cX)
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) key
  have c2 : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX).le
  have c3 : X ≤ H₂ + Kd * ell R₀ := max_le (by nlinarith) (by linarith)
  rw [Real.rpow_one]
  calc C₂ * (⌈X⌉₊ : ℝ) ≤ max C₂ 0 * (⌈X⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    _ ≤ max C₂ 0 * ((H₂ + Kd + 1) * (1 + ell R₀)) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        nlinarith [mul_nonneg h20 l0]
    _ = _ := by ring

include ad fin nz lt transfer in
/-- **The bound of (c)** for the adapted list; Lemma `ev` is not used. -/
theorem adapted_c {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AdaptedBound φ (values51 φ α fun j => action hs (B j)) (1 + ε) := by
  refine bound_of_nonconstant v φ _ (by linarith) fun u hu E₀ _ => ?_
  by_cases pos : 0 < a + r
  swap
  · exact ⟨E₀, inferInstance, le_rfl, 0, le_rfl, fun R₀ d _ => absurd d (degree_empty pos R₀)⟩
  obtain ⟨g, xt, hxt⟩ : ∃ (g : ℕ) (xt : Fin g → S → ℝ),
      Fam.limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt := by
    obtain ⟨g, f, -, hf⟩ := fin.fin_param
    exact ⟨g, f, hf.symm⟩
  obtain ⟨E, nf, le, c, N, Kd, hc0, hc, hK, h⟩ :=
    transfer S hs L a r B p hp pos ad g xt hxt E₁ v φ α nz lt u hu E₀
  have sm := listSupport_smooth hs B
  obtain ⟨τ, ν, κ, σ, hF, hσ, M₁, hM⟩ := scales_c S hs sm ⟨p, hp⟩ xt hxt hc0 hc hε hε1 N
  obtain ⟨H₀, C₂, bd⟩ := h τ ν κ hF σ hσ
  let X₀ := max 1 (max H₀ (Real.exp M₁))
  have x1 : 1 ≤ X₀ := le_max_left _ _
  refine ⟨E, nf, le, max C₂ 0 * (X₀ + Kd) ^ (1 + ε),
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by linarith) _), fun R₀ d du => ?_⟩
  have l0 := ell_nonneg R₀
  let X := X₀ + Kd * ell R₀
  have x0X : X₀ ≤ X := le_add_of_nonneg_right (mul_nonneg hK l0)
  have kX : Kd * ell R₀ ≤ X := le_add_of_nonneg_left (zero_le_one.trans x1)
  have hX1 : 1 ≤ X := x1.trans x0X
  have hX0 : 0 < X := by linarith
  have m1 : M₁ ≤ Real.log X := by
    rw [← Real.log_exp M₁]
    refine Real.log_le_log (Real.exp_pos _) ?_
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans x0X
  obtain ⟨H, a1, a2, a3⟩ := hM (Real.log X) m1
  rw [Real.exp_log hX0] at a1
  have hH0 : (0 : ℝ) < H := hX0.trans_le a1
  have b1 : H₀ ≤ H := (((le_max_left _ _).trans (le_max_right _ _)).trans x0X).trans a1
  have b2 : Kd * ell R₀ ≤ H := kX.trans a1
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (bd H b1 a3 R₀ d du b2)
  have c1 : (H : ℝ) ≤ X ^ (1 + ε) := by
    rw [Real.rpow_def_of_pos hX0, ← Real.log_le_iff_le_exp hH0]
    linarith
  have c2 : X ≤ (X₀ + Kd) * (1 + ell R₀) := by
    simp only [X]
    nlinarith
  calc C₂ * (H : ℝ) ≤ max C₂ 0 * (H : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hH0.le
    _ ≤ max C₂ 0 * ((X₀ + Kd) * (1 + ell R₀)) ^ (1 + ε) :=
        mul_le_mul_of_nonneg_left (c1.trans (Real.rpow_le_rpow hX0.le c2 (by linarith)))
          (le_max_right _ _)
    _ = _ := by
        rw [Real.mul_rpow (by linarith) (by linarith)]
        ring

end Adapted

end
end CandidateI.Thin.Final
