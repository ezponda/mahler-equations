import CandidateI.Values.ConjectureBound
import CandidateI.Values.DensityConstant
import CandidateI.Sections.DataField
import CandidateI.Trace.Rays
import TwoBases
import trust.CutLib

/-!
# Article I, Section 6, "How much density is sufficient": the second construction

Printed text (`transfer.tex`, end of the paragraph after Lemma 6.2): "Our two constructions give a positive constant
independent of `d, J`." The second construction is the separation by phases of Section 7. Its density is `1/16`
(Lemma 7.1). This module proves that (shifts) holds at arbitrarily large scales with this density, for all `d, J`:

* `face_scales`: under the support condition of Theorem 2.8, rays included;
* `two_bases_scales`: for supported dilations `w b^r b'^k`, `w ≤ C`, with any integers `b, b' > 1`;
* `two_directions_scales`: under the hypothesis of Corollary 8.3.

`face_independent` and `two_directions_independent` are the conclusion of the paragraph for these lists.

The phases are those of `StableI.Face.effectiveFaceAngles` and `BetaI.TwoBases.effectiveFaceAngles`, and the centres those
of `Printed.score_any`. No external input is used: the multipliers on the rays come from
`StableI.Face.elementaryRayMultipliers`.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Finset Real NumberField Filter
open CandidateI.Trace
open I4Base.Operators (action)
open scoped Classical

namespace CandidateI.Values

noncomputable section

variable {S : Alphabet}

/-! ### From phases to scales -/

/-- The phases of Section 7 at scales `H` with `M² < H ≤ 4^M`: more than `N log M` phases `φ_i` with `‖h φ_i‖ > M⁻⁴⁰` for
`1 ≤ h ≤ M³` and `‖n φ_i‖ ≤ J M⁻⁵²` for `n ∈ 𝓝`, with at most one exception `i` for each `n`. -/
def Phases (S : Alphabet) (supported : ℕ → Prop) : Prop :=
  ∀ (J : ℕ) (N : ℝ), 0 ≤ N → ∀ᶠ M : ℕ in atTop, ∃ (H : ℕ) (T : Finset ℕ),
    M ^ 2 < H ∧ H ≤ 4 ^ M ∧ ⌈N * log M⌉₊ < T.card ∧ ∃ φ : ↥T → ℝ,
      (∀ a, admissible (M ^ 3) (1 / (M : ℝ) ^ 40) (φ a)) ∧
      ∀ n ∈ multipleSet S H M J supported,
        ∃ bad : Finset ↥T, bad.card ≤ 1 ∧ ∀ i ∉ bad, near (φ i) n (J / (M : ℝ) ^ 52)

theorem four_pow_le (M : ℕ) : (4 : ℝ) ^ M ≤ exp (2 * M) := by
  have h : (4 : ℝ) ≤ exp 2 := by
    have h1 := add_one_le_exp (1 : ℝ)
    have h2 : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    rw [h2]
    nlinarith
  calc (4 : ℝ) ^ M ≤ exp 2 ^ M := pow_le_pow_left₀ (by norm_num) h M
    _ = exp (2 * M) := by rw [← exp_nat_mul, mul_comm]

/-- Lemma 7.1 applied to the phases: (shifts) holds at arbitrarily large scales with `c₀ = 1/16`, for all `d, J`. -/
theorem scales_of_phases {supported : ℕ → Prop} (smooth : ∀ s, supported s → Smooth S s)
    (h : Phases S supported) (d J : ℕ) : LargeScales S supported d J (1 / 16) := by
  have main : ∀ d : ℕ, 0 < d → LargeScales S supported d J (1 / 16) := by
    intro d pd
    refine ⟨2, fun M₀ => ?_⟩
    obtain ⟨M, hM, score, ge, two⟩ := ((h J (2 * (10 ^ 10 : ℝ) * (d : ℝ) ^ 2) (by positivity)).and
      ((Printed.score_any pd J).and ((eventually_ge_atTop M₀).and (eventually_ge_atTop 2)))).exists
    obtain ⟨H, T, low, top, count, φ, adm, test⟩ := hM
    have pM : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have logM : 0 < log (M : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < M))
    have eq : scoreCount M d = ⌈2 * (10 ^ 10 : ℝ) * (d : ℝ) ^ 2 * log M⌉₊ := by
      unfold scoreCount
      rw [log_pow]
      congr 1
      push_cast
      ring
    have pos : 0 < scoreCount M d := by
      rw [eq]
      have : (0 : ℝ) < d := by exact_mod_cast pd
      exact Nat.ceil_pos.mpr (by positivity)
    obtain ⟨T', sub, sz⟩ := exists_subset_card_eq ((eq.trans_le count.le) : scoreCount M d ≤ T.card)
    let e : Fin (scoreCount M d) ≃ ↥T' := (T'.equivFinOfCardEq sz).symm
    let g : Fin (scoreCount M d) → ↥T := fun i => ⟨(e i).val, sub (e i).property⟩
    have inj : Function.Injective g := fun i j h =>
      e.injective (Subtype.ext (congrArg (fun x : ↥T => x.val) h))
    have printed : ShiftsPrinted.PrintedShifts S supported d J (1 / 16) (H : ℝ) M (M ^ 2) := by
      refine score H (Nat.cast_nonneg _) (ShiftsPrinted.printedN S supported H M J) (fun i => φ (g i))
        (fun i m h1 h2 => adm (g i) m h1 h2 _) ?_
      rintro n ⟨pn, hn, s, hs, low, dv⟩
      have mem : n ∈ multipleSet S H M J supported := by
        refine ⟨pn, by exact_mod_cast hn, s, smooth s hs, hs, ?_, dv⟩
        rw [div_le_iff₀ (by positivity)] at low
        exact_mod_cast low
      obtain ⟨bad, card, close⟩ := test n mem
      have good (i : Fin (scoreCount M d)) (hi : g i ∉ bad) :
          |n * φ (g i) - round (n * φ (g i))| ≤ J / (M : ℝ) ^ 52 := by
        obtain ⟨k, hk⟩ := close _ hi
        exact (round_le _ k).trans hk
      by_cases one : ∃ i, g i ∈ bad
      · obtain ⟨i₀, h₀⟩ := one
        exact ⟨i₀, fun i hi => good i fun hb => hi (inj (Finset.card_le_one.mp card _ hb _ h₀))⟩
      · exact ⟨⟨0, pos⟩, fun i _ => good i fun hb => one ⟨i, hb⟩⟩
    refine ⟨M, ge, H, by exact_mod_cast low, ?_, separated_of_printed printed⟩
    exact (by exact_mod_cast top : (H : ℝ) ≤ 4 ^ M).trans (four_pow_le M)
  rcases Nat.eq_zero_or_pos d with rfl | pd
  · obtain ⟨A, all⟩ := main 1 one_pos
    refine ⟨A, fun M₀ => ?_⟩
    obtain ⟨M, ge, H, low, top, E, ran, dens, sep⟩ := all M₀
    refine ⟨M, ge, H, low, top, E, ran, dens, fun x y hx hy => sep x y ?_ ?_⟩
    · obtain ⟨j, hj, t, ht, e⟩ := hx
      exact ⟨j, hj, t, Or.inl ht, e⟩
    · obtain ⟨j, hj, t, ht, e⟩ := hy
      exact ⟨j, hj, t, Or.inl ht, e⟩
  · exact main d pd

theorem smooth_support {L : Labels} {I : Type} (B : I → L → RowRing S) (s : ℕ)
    (h : FacePrinted.PrintedSupport B s) : Smooth S s := by
  obtain ⟨_, _, a, rfl, -⟩ := h
  exact ⟨a, rfl⟩

/-- The phases under `FaceSupport`, from a presentation of the list. -/
theorem phases_of_face (hS : PrimeSet S) {I : Type} {f : I → Series} (a : ∀ i, Effective.Data S (f i))
    {ι : Type} [Fintype ι] (base : ι → Expn S) (pos : ∀ i, 1 < index S (base i)) {p q U : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) {c loss : ℝ} (pc : 0 < c)
    (cover : FaceSupport base p q c loss U (Effective.support a)) : Phases S (Effective.support a) := by
  obtain ⟨R, pR, primitive, support⟩ := normalizeFaceSupport hS base pos cover
  intro J N pN
  obtain ⟨W, -, h⟩ := StableI.Face.effectiveFaceAngles hS StableI.Face.elementaryRayMultipliers
    (fun i : ↥R => i.val) Subtype.val_injective (fun i => pR i i.property) (fun i => primitive i i.property)
    hp hq ne pc a support J pN
  filter_upwards [h] with M hM
  obtain ⟨H, T, h1, h2, -, -, h3, h4⟩ := hM
  exact ⟨H, T, h1, h2, h3, h4⟩

/-! ### Theorem 2.8 and Corollary 8.3 -/

section Lists
variable {L : Labels} {I : Type} [Fintype I]

/-- **Section 6, "a positive constant independent of `d, J`", for the second construction.** Under the support condition
of Theorem 2.8 (distinct primes `p, q ∈ S`, `c > 0`, finitely many bases `b_k > 1`, and every supported dilation satisfies
(i), (ii) or (iii)), (shifts) holds at arbitrarily large scales with the density `1/16`, for all `d, J`.
Uses: none. Difference: the printed `C ≥ 1` is not needed. -/
theorem face_scales (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (ne : p ≠ q) {c C : ℝ} (pc : 0 < c)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ k, 1 < b k)
    (cond : ∀ s, FacePrinted.PrintedSupport B s → FacePrinted.PrintedFace p q c C b s) :
    ∀ d J : ℕ, LargeScales S (FacePrinted.PrintedSupport B) d J (1 / 16) := by
  obtain ⟨a, base, same, pos, cover⟩ := FacePrinted.printed_to_formal (f := fun i => action hS (B i)) hS B reg
    (fun _ => rfl) hpS hqS b hb cond
  have h := phases_of_face hS a base pos (hS p hpS) (hS q hqS) ne pc cover
  rw [show Effective.support a = FacePrinted.PrintedSupport B from funext fun t => propext (same t)] at h
  exact scales_of_phases (smooth_support B) h

/-- The same for supported dilations `s = w b^r b'^k`, `w ≤ C`, with integers `b, b' > 1`, coprime or not. For coprime
`b, b'` the phases are those of Remark 2.9. If a prime divides both, condition (ii) holds.
Uses: none. Difference: for a common prime the paper takes `c₀ = 1/p` at `H = 2^M`; here the density is `1/16`. -/
theorem two_bases_scales (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    {b b' C : ℕ} (hb : 1 < b) (hb' : 1 < b')
    (form : ∀ s, FacePrinted.PrintedSupport B s → ∃ w r k : ℕ, w ≤ C ∧ s = w * b ^ r * b' ^ k) :
    ∀ d J : ℕ, LargeScales S (FacePrinted.PrintedSupport B) d J (1 / 16) := by
  obtain ⟨D, N, one, hDN⟩ := I4Base.Operators.commonVector B reg
  let a : ∀ i, Effective.Data S (action hS (B i)) := fun i => FacePrinted.data hS (B i) D (N i) one (hDN i) rfl
  have cover : BetaI.TwoBases.Support b b' (log ((C + 1 : ℕ) : ℝ)) (Effective.support a) :=
    BetaI.TwoBases.supportOfTranslates (Nat.succ_pos C) fun t ht => by
      have mem : FacePrinted.PrintedSupport B t := ht
      obtain ⟨w, r, k, wC, e⟩ := form t mem
      exact ⟨w, r, k, wC.trans (Nat.le_succ C), e⟩
  have h : Phases S (Effective.support a) := by
    by_cases cop : b.Coprime b'
    · intro J N pN
      obtain ⟨W, -, h⟩ := BetaI.TwoBases.effectiveFaceAngles hS hb hb' cop a cover J pN
      filter_upwards [h] with M hM
      obtain ⟨H, T, h1, h2, -, -, h3, h4⟩ := hM
      exact ⟨H, T, h1, h2, h3, h4⟩
    · obtain ⟨l, hl, dl⟩ := Nat.exists_prime_and_dvd (show b.gcd b' ≠ 1 from cop)
      obtain ⟨r, hr, pr⟩ := Nat.exists_infinite_primes (l + 1)
      have pp : 0 < log (b : ℝ) := log_pos (by exact_mod_cast hb)
      have pq : 0 < log (b' : ℝ) := log_pos (by exact_mod_cast hb')
      have pl : 0 < log (l : ℝ) := log_pos (by exact_mod_cast hl.one_lt)
      refine phases_of_face hS a (show Empty → Expn S from fun i => nomatch i) (by intro i; cases i)
        (U := 0) (c := log l / (log b + log b'))
        (loss := log l / (log b + log b') * log ((C + 1 : ℕ) : ℝ)) hl pr (by omega) (by positivity) ?_
      intro t ht
      by_cases z : t = 0
      · left
        rw [z, Nat.cast_zero]
        positivity
      · exact Or.inr (Or.inl (BetaI.TwoBases.frequentPrime hb hb' hl (dl.trans (Nat.gcd_dvd_left b b'))
          (dl.trans (Nat.gcd_dvd_right b b')) cover ht (Nat.pos_of_ne_zero z)))
  exact scales_of_phases (smooth_support B) h

/-- **The second construction under the hypothesis of Corollary 8.3**: a common denominator `Q`, `Q(0) = 1`, of the entries
whose support spans at most two dimensions. For all `d, J`, (shifts) holds at arbitrarily large scales with density `1/16`.
Uses: none. Difference: `Q` is any common denominator; the printed `Δ` is the least one. -/
theorem two_directions_scales (hS : PrimeSet S) (B : I → L → RowRing S) (Q : MvPolynomial S K)
    (one : MvPolynomial.constantCoeff Q = 1)
    (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * B i j = N)
    (dim : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ)))) ≤ 2) :
    ∀ d J : ℕ, LargeScales S (FacePrinted.PrintedSupport B) d J (1 / 16) := by
  have reg : ∀ i j, RegularOperator S (B i j) := fun i j => by
    obtain ⟨N, hN⟩ := num i j
    exact ⟨N, Q, one, hN⟩
  have mem (s : ℕ) (h : FacePrinted.PrintedSupport B s) : s ∈ Thin.Final.listSupport B :=
    (PrincipalNotation.support_mem B s).mp h
  rcases Rays.support_form hS B Q one num dim with ⟨-, C, hC⟩ | ⟨a, prim, -, -, C, hC⟩ |
    ⟨a, a', prim, prim', -, -, -, -, C, hC⟩
  · exact two_bases_scales hS B reg (b := 2) (b' := 3) (C := C) (by norm_num) (by norm_num)
      fun s h => ⟨s, 0, 0, hC s (mem s h), by simp⟩
  · have hb : 1 < index S a := Thin.Cons.two_le_index hS prim.ne_zero
    refine two_bases_scales hS B reg (b' := 2) (C := C) hb (by norm_num) fun s h => ?_
    obtain ⟨w, r, -, wC, e⟩ := hC s (mem s h)
    exact ⟨w, r, 0, wC, by rw [e, pow_zero, mul_one]⟩
  · refine two_bases_scales hS B reg (C := C) (Thin.Cons.two_le_index hS prim.ne_zero)
      (Thin.Cons.two_le_index hS prim'.ne_zero) fun s h => ?_
    obtain ⟨w, r, k, -, wC, e⟩ := hC s (mem s h)
    exact ⟨w, r, k, wC, e⟩

/-! ### Independence of the values -/

/-- The conclusion of the paragraph in the given complex embedding, with the field `E` chosen: if one `c₀ > 0` serves for
all `d, J`, the values at every algebraic `0 < |α| < 1` of a list with independent classes are algebraically independent
over `K`. Uses: none. -/
theorem independent_complex (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (independent : LinearIndependent K fun i => I4Base.Operators.symbolClass (B i)) {c₀ : ℝ} (pc : 0 < c₀)
    (scales : ∀ d J : ℕ, LargeScales S (FacePrinted.PrintedSupport B) d J c₀) {α : K} (nz : α ≠ 0)
    (lt : ‖embed α‖ < 1) :
    AlgebraicIndependent K (complexValue (fun i => action hS (B i)) α) := by
  obtain ⟨E, _, hα, hB, hχ⟩ := Sections.data_field B reg α
  have h := independent_of_constant hS B reg independent embed nz lt E hα hB hχ 1 (Or.inr rfl)
    (StableI.Face.Evaluation.complex embed E) pc scales
  rw [embed_algebra] at h
  exact h

/-- **Independence through the paragraph for the lists of Theorem 2.8**, at every embedding of `K` whose absolute value is
that of a place on `E` (`Extension φ E η`), as in Lemma 6.2.
Uses: none. Difference: none beyond those of Lemma 6.2. -/
theorem face_independent_at_place (hS : PrimeSet S) (B : I → L → RowRing S)
    (reg : ∀ i j, RegularOperator S (B i j))
    (independent : LinearIndependent K fun i => I4Base.Operators.symbolClass (B i))
    {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (ne : p ≠ q) {c C : ℝ} (pc : 0 < c)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ k, 1 < b k)
    (cond : ∀ s, FacePrinted.PrintedSupport B s → FacePrinted.PrintedFace p q c C b s)
    {F : Type} [NormedField F] [CompleteSpace F] (φ : K →+* F) {α : K} (nz : α ≠ 0)
    (lt : ‖φ α‖ < 1) (E : IntermediateField ℚ K) [NumberField E] (hα : α ∈ E)
    (hB : ∀ i j b, MvPowerSeries.coeff b (B i j) ∈ E)
    (hχ : ∀ (j : L) (a : ArticleI.Label), j.val = some a → (∃ i, B i j ≠ 0) →
      ∀ n : ℕ, a.χ (n : ZMod a.level) ∈ E) (η : ℝ) (kind : η = 0 ∨ η = 1) (ext : Extension φ E η) :
    let _ := φ.toAlgebra
    AlgebraicIndependent K (values51 φ α fun i => action hS (B i)) :=
  independent_of_constant hS B reg independent φ nz lt E hα hB hχ η kind ext (by norm_num)
    (face_scales hS B reg hpS hqS ne pc b hb cond)

/-- **The same in the given complex embedding**, at every algebraic `0 < |α| < 1`. Uses: none. -/
theorem face_independent (hS : PrimeSet S) (B : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (B i j))
    (independent : LinearIndependent K fun i => I4Base.Operators.symbolClass (B i))
    {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (ne : p ≠ q) {c C : ℝ} (pc : 0 < c)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ k, 1 < b k)
    (cond : ∀ s, FacePrinted.PrintedSupport B s → FacePrinted.PrintedFace p q c C b s)
    {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    AlgebraicIndependent K (complexValue (fun i => action hS (B i)) α) :=
  independent_complex hS B reg independent (by norm_num) (face_scales hS B reg hpS hqS ne pc b hb cond) nz lt

/-- **The same for the lists of Corollary 8.3.** Uses: none. -/
theorem two_directions_independent (hS : PrimeSet S) (B : I → L → RowRing S)
    (independent : LinearIndependent K fun i => I4Base.Operators.symbolClass (B i)) (Q : MvPolynomial S K)
    (one : MvPolynomial.constantCoeff Q = 1)
    (num : ∀ i j, ∃ N : MvPolynomial S K, (Q : RowRing S) * B i j = N)
    (dim : Module.finrank ℚ (Submodule.span ℚ (Width.vec '' (Q.support : Set (S →₀ ℕ)))) ≤ 2)
    {α : K} (nz : α ≠ 0) (lt : ‖embed α‖ < 1) :
    AlgebraicIndependent K (complexValue (fun i => action hS (B i)) α) :=
  independent_complex hS B (fun i j => by
    obtain ⟨N, hN⟩ := num i j
    exact ⟨N, Q, one, hN⟩) independent (by norm_num) (two_directions_scales hS B Q one num dim) nz lt

end Lists

end

end CandidateI.Values

open Lean Meta Elab Command CandidateTrust.CutLib in
run_meta do
  let names := #[``CandidateI.Values.face_scales, ``CandidateI.Values.two_bases_scales,
    ``CandidateI.Values.two_directions_scales, ``CandidateI.Values.independent_complex,
    ``CandidateI.Values.face_independent_at_place, ``CandidateI.Values.face_independent,
    ``CandidateI.Values.two_directions_independent]
  let size ← checkUnion names
    [`w546447.w765667, `Check103.rational, `Check103.published, `I4Descenso.arithmetic,
      `Matveev.matveev_real, `Matveev.matveev, `Port103.provider, `Port103.realQ]
    [`P, `Q, `Statements.EffectiveSubspaceProved, `Matveev]
  logInfo m!"Second construction: {names.size} theorems free of the provider and of Matveev (union {size})"
