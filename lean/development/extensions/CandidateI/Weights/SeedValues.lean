import CandidateI.Weights.DerivedSeries
import CandidateI.Thin.ConsExample

/-!
# Corollaries 16.11 and 16.12: the derivatives as values of the series `F_B`

`E_Θ(x) = ∑_{u ∈ ℕ^S} Θ(α^{s(u)}) x^u` for `Θ(z) = z` or `Θ(z) = z / (1 - z)`.

* `value_none`, `value_lambert`: over any complete normed field, with `t = φ(α)`, `|t| < 1`, and `λ ∈ K^S`,
  the series of `∂^j E_Θ` at `φ(λ)` is the value at `t` of `F_B`, `B = B_{λ,j}` in the component of `Θ`.
* `symb_independent_family`: independence of the symbols modulo polynomials for a finite family.
* `independent_of_forms`: if no nontrivial combination of the symbols is polynomial, the ideal of Theorem 2.1
  is zero, so the values are algebraically independent.
-/

set_option autoImplicit false

namespace CandidateI.Weights
noncomputable section
open Finset ArticleI ArticleI.Manuscript I4Base I4Contacto Filter Topology

variable {S : Alphabet}

/-- The coefficients `Θ(t^{s(u)})` of `E_Θ` at `t`: `Θ(z) = z` for `false`, `Θ(z) = z / (1 - z)` for `true`. -/
def seedCoeff {Ω : Type} [Field Ω] (S : Alphabet) (t : Ω) : Bool → (S →₀ ℕ) → Ω
  | false => fun u => t ^ index S u
  | true => fun u => t ^ index S u / (1 - t ^ index S u)

theorem seedCoeff_rapid {Ω : Type} [NormedField Ω] (hS : PrimeSet S) {t : Ω}
    (ht : ‖t‖ < 1) (Θ : Bool) : Rapid (seedCoeff S t Θ) := by
  cases Θ
  · exact rapid_power hS ht
  · exact rapid_lambert hS ht

/-! ### The value of `B g` as a sum over the dilations -/

theorem hasSum_of_eq {A : Type*} [AddCommMonoid A] [TopologicalSpace A] {f g : ℕ → A} {a : A}
    (h : ∀ m, f m = g m) (H : HasSum g a) : HasSum f a := by
  rwa [funext h]

section Exchange
variable {Ω : Type} [NormedField Ω] [CompleteSpace Ω]

/-- If `|φ(g_n)| ≤ 1`, the value at `t = φ(α)` of the series `B g = ∑_a B_a g(z^{s(a)})` is
`∑_a φ(B_a) g(t^{s(a)})`. -/
theorem operateRow_hasSum (hS : PrimeSet S) (φ : K →+* Ω) {B : RowRing S}
    (reg : RegularOperator S B) {α : K} (lt : ‖φ α‖ < 1) (g : Series)
    (g0 : PowerSeries.constantCoeff g = 0) (hg : ∀ n, ‖φ (PowerSeries.coeff n g)‖ ≤ 1)
    (W : (S →₀ ℕ) → Ω)
    (hW : ∀ a, HasSum (fun m => φ (PowerSeries.coeff m g) * (φ α ^ index S a) ^ m) (W a)) :
    HasSum (placeTerm φ (φ α) (operateRow hS B g))
      (∑' a : S →₀ ℕ, φ (MvPowerSeries.coeff a B) * W a) := by
  classical
  set t := φ α with ht
  have t0 : 0 ≤ ‖t‖ := norm_nonneg t
  let G : (S →₀ ℕ) × ℕ → Ω := fun x =>
    φ (MvPowerSeries.coeff x.1 B) * (φ (PowerSeries.coeff x.2 (V (index S x.1) g)) * t ^ x.2)
  -- the row sums
  have row (a : S →₀ ℕ) : HasSum (fun n => G (a, n)) (φ (MvPowerSeries.coeff a B) * W a) := by
    refine HasSum.mul_left _ ?_
    have pos := indexPos hS a
    have inj : Function.Injective fun m : ℕ => index S a * m :=
      fun x y h => Nat.eq_of_mul_eq_mul_left pos h
    refine (inj.hasSum_iff fun n hn => ?_).1 ?_
    · have nd : ¬ index S a ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
      rw [V, PowerSeries.coeff_mk, ite_eq_right nd, map_zero, zero_mul]
    · refine hasSum_of_eq (fun m => ?_) (hW a)
      simp only [Function.comp_apply]
      rw [V, PowerSeries.coeff_mk, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ pos,
        pow_mul]
  -- absolute summability
  have geo (s : ℕ) : HasSum (fun n => if s ≤ n then ‖t‖ ^ n else 0) (‖t‖ ^ s * (1 - ‖t‖)⁻¹) := by
    have inj : Function.Injective fun m : ℕ => s + m := fun x y h => Nat.add_left_cancel h
    refine (inj.hasSum_iff fun n hn => ?_).1 ?_
    · refine ite_eq_right fun le => hn ⟨n - s, ?_⟩
      simp only
      omega
    · have h := (hasSum_geometric_of_lt_one t0 lt).mul_left (‖t‖ ^ s)
      refine hasSum_of_eq (fun m => ?_) h
      simp only [Function.comp_apply]
      rw [ite_eq_left (Nat.le_add_right s m), pow_add]
  have bound (a : S →₀ ℕ) (n : ℕ) :
      ‖G (a, n)‖ ≤ ‖φ (MvPowerSeries.coeff a B)‖ * (if index S a ≤ n then ‖t‖ ^ n else 0) := by
    simp only [G, norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [V, PowerSeries.coeff_mk]
    by_cases d : index S a ∣ n
    · rw [ite_eq_left d]
      rcases Nat.eq_zero_or_pos n with rfl | pos
      · rw [Nat.zero_div, PowerSeries.coeff_zero_eq_constantCoeff_apply, g0, map_zero, norm_zero,
          zero_mul]
        split_ifs <;> positivity
      · rw [ite_eq_left (Nat.le_of_dvd pos d)]
        exact mul_le_of_le_one_left (by positivity) (hg _)
    · rw [ite_eq_right d, map_zero, norm_zero, zero_mul]
      split_ifs <;> positivity
  have sG : Summable fun x => ‖G x‖ := by
    rw [summable_prod_of_nonneg fun x => norm_nonneg (G x)]
    have rows (a : S →₀ ℕ) : Summable fun n => ‖G (a, n)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (bound a) ((geo _).mul_left _).summable
    refine ⟨rows, ?_⟩
    have s := (PrincipalFamily.symbolSum hS φ reg lt).mul_right (1 - ‖t‖)⁻¹
    refine Summable.of_nonneg_of_le (fun a => tsum_nonneg fun _ => norm_nonneg _) (fun a => ?_) s
    refine ((rows a).tsum_le_tsum (bound a) ((geo _).mul_left _).summable).trans (le_of_eq ?_)
    rw [((geo (index S a)).mul_left _).tsum_eq, norm_mul, norm_pow, mul_assoc]
  -- exchange
  have total : HasSum G (∑' a : S →₀ ℕ, φ (MvPowerSeries.coeff a B) * W a) := by
    have h := sG.of_norm.hasSum
    rwa [← (h.prod_fiberwise row).tsum_eq] at h
  have swapped : HasSum (fun x : ℕ × (S →₀ ℕ) => G (x.2, x.1))
      (∑' a : S →₀ ℕ, φ (MvPowerSeries.coeff a B) * W a) :=
    ((Equiv.prodComm ℕ (S →₀ ℕ)).hasSum_iff (f := G)).2 total
  refine swapped.prod_fiberwise fun n => ?_
  have out (a : S →₀ ℕ) (h : a ∉ operatorTerms hS n) : G (a, n) = 0 := by
    have big : n < index S a := by simpa [operatorTerms] using h
    have := bound a n
    rw [ite_eq_right (by omega), mul_zero] at this
    exact norm_le_zero_iff.1 this
  have h : HasSum (fun a => G (a, n)) (∑ a ∈ operatorTerms hS n, G (a, n)) :=
    hasSum_sum_of_ne_finset_zero out
  have e : ∑ a ∈ operatorTerms hS n, G (a, n) = placeTerm φ t (operateRow hS B g) n := by
    rw [placeTerm, operateRow_read hS _ g0, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [G, map_mul, mul_assoc]
  rwa [e] at h

/-- The value for the seed `z`. -/
theorem value_none (hS : PrimeSet S) (φ : K →+* Ω) {B : RowRing S} (reg : RegularOperator S B)
    {α : K} (lt : ‖φ α‖ < 1) :
    HasSum (placeTerm φ (φ α) (operateRow hS B (basisSeed none)))
      (∑' a : S →₀ ℕ, φ (MvPowerSeries.coeff a B) * φ α ^ index S a) := by
  have e : basisSeed none = PowerSeries.X := impulseSeed
  rw [e]
  refine operateRow_hasSum hS φ reg lt _ PowerSeries.constantCoeff_X (fun n => ?_) _ fun a => ?_
  · rw [PowerSeries.coeff_X]
    split_ifs <;> simp
  · refine hasSum_of_eq (fun m => ?_) (hasSum_ite_eq 1 (φ α ^ index S a))
    rw [PowerSeries.coeff_X]
    split_ifs with h
    · rw [h, map_one, one_mul, pow_one]
    · rw [map_zero, zero_mul]

/-- The value for the seed `z / (1 - z)`. -/
theorem value_lambert (hS : PrimeSet S) (φ : K →+* Ω) {B : RowRing S} (reg : RegularOperator S B)
    {α : K} (lt : ‖φ α‖ < 1) :
    HasSum (placeTerm φ (φ α) (operateRow hS B (basisSeed (some Thin.Cons.labelOne))))
      (∑' a : S →₀ ℕ, φ (MvPowerSeries.coeff a B) *
        (φ α ^ index S a / (1 - φ α ^ index S a))) := by
  refine operateRow_hasSum hS φ reg lt _ (basisZero _) (fun n => ?_) _ fun a => ?_
  · rw [Thin.Cons.basisSeed_one, PowerSeries.coeff_mk]
    split_ifs <;> simp
  · set w := φ α ^ index S a with hw
    have wlt : ‖w‖ < 1 := by
      rw [hw, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) lt (indexPos hS a).ne'
    have ne : (1 : Ω) - w ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h, norm_one] at wlt
      exact lt_irrefl _ wlt
    have h := (hasSum_geometric_of_norm_lt_one wlt).sub (hasSum_ite_eq 0 (1 : Ω))
    have e : (1 - w)⁻¹ - 1 = w / (1 - w) := by
      rw [eq_div_iff ne, sub_mul, inv_mul_cancel₀ ne]
      ring
    rw [e] at h
    refine hasSum_of_eq (fun m => ?_) h
    rw [Thin.Cons.basisSeed_one, PowerSeries.coeff_mk]
    split_ifs with h
    · rw [h, map_zero, zero_mul, pow_zero, sub_self]
    · rw [map_one, one_mul, sub_zero]

end Exchange

/-! ### Lists of symbols in the two components -/

/-- The labels of the two seeds: `none` is `z` and `some labelOne` is `z / (1 - z)`. -/
def seedLabel : Bool → Option Label
  | false => none
  | true => some Thin.Cons.labelOne

open scoped Classical in
/-- The two seeds `z` and `z / (1 - z)`. -/
def twoLabels : Labels := {none, some Thin.Cons.labelOne}

theorem seedLabel_mem (Θ : Bool) : seedLabel Θ ∈ twoLabels := by
  cases Θ <;> simp [seedLabel, twoLabels]

theorem seedLabel_injective : Function.Injective seedLabel := by
  intro a b h
  cases a <;> cases b <;> simp_all [seedLabel]

open scoped Classical in
/-- The symbol vector with `B_{λ,j}` in the component of `Θ` and zero in the other. -/
def vecSymb (Θ : Bool) (l : S → K) (j : S → ℕ) : twoLabels → RowRing S := fun h =>
  if h.val = seedLabel Θ then symb l j else 0

theorem zero_regular : RegularOperator S (0 : RowRing S) :=
  ⟨0, 1, by simp, by simp⟩

theorem vecSymb_regular (Θ : Bool) (l : S → K) (j : S → ℕ) (h : twoLabels) :
    RegularOperator S (vecSymb Θ l j h) := by
  unfold vecSymb
  split_ifs
  · exact symb_regular l j
  · exact zero_regular

theorem operateRow_zero (hS : PrimeSet S) {g : Series} (g0 : PowerSeries.constantCoeff g = 0) :
    operateRow hS (0 : RowRing S) g = 0 := by
  ext n
  rw [operateRow_read hS _ g0]
  simp

theorem action_vecSymb (hS : PrimeSet S) (Θ : Bool) (l : S → K) (j : S → ℕ) :
    Operators.action hS (vecSymb Θ l j) = operateRow hS (symb l j) (basisSeed (seedLabel Θ)) := by
  rw [Operators.action, Finset.sum_eq_single ⟨seedLabel Θ, seedLabel_mem Θ⟩]
  · rw [vecSymb, ite_eq_left rfl]
  · intro h _ ne
    rw [vecSymb, ite_eq_right fun e => ne (Subtype.ext e), operateRow_zero hS (basisZero _)]
  · exact fun no => absurd (mem_univ _) no

section Values
variable {Ω : Type} [NormedField Ω]

theorem map_dcoef (φ : K →+* Ω) (l : K) (j n : ℕ) : φ (dcoef l j n) = dcoef (φ l) j n := by
  rw [dcoef, dcoef, map_mul, map_natCast, map_pow]

/-- The series of `∂^j E_Θ` at `φ(λ)`, in terms of the symbol `B_{λ,j}`. -/
theorem derivSeries_symb (φ : K →+* Ω) (α : K) (Θ : Bool) (l : S → K) (j : S → ℕ) :
    derivSeries (seedCoeff S (φ α) Θ) j (fun p => φ (l p)) =
      ∑' a : S →₀ ℕ, φ (MvPowerSeries.coeff a (symb l j)) * seedCoeff S (φ α) Θ a := by
  refine tsum_congr fun a => ?_
  rw [coeff_symb, map_prod, mul_comm]
  simp only [map_dcoef]

variable [CompleteSpace Ω]

/-- **The derivative `∂^j E_Θ(λ)` is the value of `F_B` for the symbol `B_{λ,j}` in the component `Θ`.** -/
theorem derivative_hasSum (hS : PrimeSet S) (φ : K →+* Ω) {α : K} (lt : ‖φ α‖ < 1) (Θ : Bool)
    (l : S → K) (j : S → ℕ) :
    HasSum (placeTerm φ (φ α) (Operators.action hS (vecSymb Θ l j)))
      (derivSeries (seedCoeff S (φ α) Θ) j fun p => φ (l p)) := by
  rw [action_vecSymb, derivSeries_symb]
  cases Θ
  · exact value_none hS φ (symb_regular l j) lt
  · exact value_lambert hS φ (symb_regular l j) lt

end Values

/-! ### Independence of a finite family -/

theorem symb_independent_family {I : Type} (l : I → S → K) (j : I → S → ℕ) (s : Finset I)
    (inj : Set.InjOn (fun i => (l i, j i)) s) (nz : ∀ i ∈ s, l i ≠ 0) (c : I → K)
    (h : ∑ i ∈ s, c i • symb (l i) (j i) ∈ Operators.polynomialRows S) : ∀ i ∈ s, c i = 0 := by
  classical
  intro i hi
  have : Nonempty I := ⟨i⟩
  let f : I → (S → K) × (S → ℕ) := fun i => (l i, j i)
  let g : (S → K) × (S → ℕ) → I := Function.invFunOn f s
  have left : ∀ i ∈ s, g (f i) = i := fun i hi => inj.leftInvOn_invFunOn hi
  have key := symb_independent (s.image f) (fun x => c (g x)) (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact nz i hi) (by
      have e : ∑ i ∈ s, c (g (f i)) • symb (f i).1 (f i).2 = ∑ i ∈ s, c i • symb (l i) (j i) :=
        Finset.sum_congr rfl fun i hi => by rw [left i hi]
      rw [Finset.sum_image fun x hx y hy h => inj hx hy h, e]
      exact h) (f i) (mem_image_of_mem f hi)
  rwa [left i hi] at key

/-- No nontrivial combination of the vectors `B_{Θ,λ,j}`, `λ ≠ 0`, is a polynomial vector. -/
theorem vecSymb_independent {I : Type} [Fintype I] (Θ : I → Bool) (l : I → S → K) (j : I → S → ℕ)
    (inj : Function.Injective fun i => (Θ i, l i, j i)) (nz : ∀ i, l i ≠ 0) (c : I → K)
    (h : ∀ k : twoLabels, ∑ i, c i • vecSymb (Θ i) (l i) (j i) k ∈ Operators.polynomialRows S) :
    c = 0 := by
  classical
  funext i
  have key := symb_independent_family l j (univ.filter fun i' => Θ i' = Θ i)
    (fun x hx y hy e => inj (by
      have h1 := (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
      simp only [Prod.mk.injEq] at e ⊢
      exact ⟨h1, e.1, e.2⟩))
    (fun i' _ => nz i') c (by
      have e : ∑ i' with Θ i' = Θ i, c i' • symb (l i') (j i') =
          ∑ i', c i' • vecSymb (Θ i') (l i') (j i') ⟨seedLabel (Θ i), seedLabel_mem _⟩ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [vecSymb]
        by_cases e : Θ i' = Θ i
        · rw [ite_eq_left e, ite_eq_left (by rw [e])]
        · rw [ite_eq_right e, ite_eq_right fun h => e (seedLabel_injective h.symm), smul_zero]
      rw [e]
      exact h _)
  exact key i (mem_filter.2 ⟨mem_univ _, rfl⟩)

theorem regularValue_zero {α k : K} (h : RegularValue 0 α k) : k = 0 := by
  obtain ⟨N, D, ⟨_, e⟩, d, v⟩ := h
  rw [mul_zero] at e
  have N0 : N = 0 := by
    apply Polynomial.coe_injective K
    rw [← e, Polynomial.coe_zero]
  rw [N0, Polynomial.eval_zero] at v
  exact (mul_eq_zero.1 v.symm).resolve_right d

/-- If no nontrivial combination of the symbols is a polynomial vector, the ideal of Theorem 2.1 is zero. -/
theorem independent_of_forms {I : Type} [Fintype I] {L : Labels} {Ω : Type} [Field Ω] [Algebra K Ω]
    (B : I → L → RowRing S) (α : K) (y : I → Ω)
    (ideal : RingHom.ker (MvPolynomial.aeval y : MvPolynomial I K →ₐ[K] Ω).toRingHom =
      Ideal.span (Thin.Final.idealForms B α))
    (ind : ∀ c : I → K, (∀ k, ∑ i, c i • B i k ∈ Operators.polynomialRows S) → c = 0) :
    AlgebraicIndependent K y := by
  have bot : Ideal.span (Thin.Final.idealForms B α) = ⊥ := by
    rw [Ideal.span_eq_bot]
    rintro _ ⟨c, C, hC, k, hk, rfl⟩
    have c0 := ind c fun k => Operators.mem_polynomialRows.2 ⟨C k, hC k⟩
    subst c0
    have C0 : C = 0 := by
      funext k
      apply MvPolynomial.coe_injective S K
      rw [hC k]
      simp
    subst C0
    have e0 : expression S L 0 = 0 := by
      simp [expression, applyOp]
    rw [e0] at hk
    rw [regularValue_zero hk]
    simp [affine]
  rw [bot] at ideal
  exact algebraicIndependent_iff_ker_eq_bot.mpr ideal

end
end CandidateI.Weights
