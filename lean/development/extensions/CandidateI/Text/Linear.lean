import CandidateI.CommonPrime
import CandidateI.Forms
import ArticleOne.I4BaseConvex
import ArticleOne.I4BaseGrid
import CandidateI.GridFunctions

/-!
# Two statements of the text without a theorem: the linear bound after Corollary 8.3 and the count of a box after Proposition 16.1

* `linear_of_two_bases`: if the two bases `s(a_1)`, `s(a_2)` have a common prime factor, the lower bound of Corollary 8.3 is linear.
* `linear_of_dim_one`: the same if the support of the common denominator `Δ` spans at most one dimension.
* `box_rank`: the rank of the translates in a box with side lengths `N_p` is `∏_p N_p - ∏_p max(0, N_p - deg_{X_p} Δ)`.
* `card_erode_box`: in a box with side lengths `N_p`, the number of translates of the support of `D` is `∏_p max(0, N_p - deg_{X_p} D)`.
* `two_by_two`: the two examples in a box of side two.

No external input is used.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Angles Real Finset MvPolynomial
open BetaI BetaI.TwoBases
open scoped Classical

namespace CandidateI.Text.Linear
noncomputable section

/-! ### After Corollary 8.3 -/

/-- The linear lower bound for a list of solutions whose supported dilations have the form `Cone p q C` of the proof of Corollary 8.3, when `p` and
`q` have a common prime factor. Uses: none. -/
theorem linear_of_common_factor {E I : Type} [Field E] [NumberField E] [Fintype I] {S : Alphabet} {f : I → Series} {α : K}
    (hs : PrimeSet S) (sol : ∀ i, SolutionOn S (f i)) (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v)
    (nz : α ≠ 0) (lt : ‖φ α‖ < 1) {p q C : ℕ} (hp : 1 < p) (hq : 1 < q) (common : ¬ p.Coprime q) (hC : 0 < C)
    (a : ∀ i, Effective.Data S (f i)) (h : Cone p q C (Effective.support a)) :
    Effective.StrictLocalBound φ f α := by
  obtain ⟨l, hl, d⟩ := Nat.exists_prime_and_dvd (show p.gcd q ≠ 1 from common)
  have pp : 0 < log p := log_pos (by exact_mod_cast hp)
  have pq : 0 < log q := log_pos (by exact_mod_cast hq)
  have pl : 0 < log l := log_pos (by exact_mod_cast hl.one_lt)
  have pc : 0 < log l / (log p + log q) := by positivity
  have pb : 0 ≤ log ((C * p * q : ℕ) : ℝ) := log_natCast_nonneg _
  refine CandidateI.CommonPrime.strict_atPlace hs sol a hl.one_lt pc
    (C := log l / (log p + log q) * log ((C * p * q : ℕ) : ℝ)) (fun t ht => ?_) v φ nz lt
  rcases Nat.eq_zero_or_pos t with rfl | pos
  · simp only [Nat.cast_zero, log_zero, mul_zero, zero_sub, Nat.factorization_zero, Finsupp.coe_zero, Pi.zero_apply, zero_mul]
    exact neg_nonpos.mpr (mul_nonneg pc.le pb)
  · exact frequentPrime hp hq hl (d.trans (Nat.gcd_dvd_left p q)) (d.trans (Nat.gcd_dvd_right p q)) (supportOfCone hp hq hC h) ht pos

/-- If the exponents in `t` span at most one dimension, they lie on one ray. -/
theorem one_ray {S : Alphabet} (hs : PrimeSet S) (t : Finset (Expn S)) (hd : Bridge.dim t ≤ 1) :
    ∃ p : ℕ, 1 < p ∧ ∀ x ∈ t, Denominator.Ray p p (index S x) := by
  have zero (p : ℕ) : Denominator.Ray p p (index S 0) := by
    rw [show index S 0 = 1 by simp [index]]
    exact Denominator.Ray.one _ _
  by_cases h : ∃ a ∈ t, a ≠ 0
  · obtain ⟨a, ha, a0⟩ := h
    refine ⟨index S a, Bridge.idx_lt hs a a0, fun x hx => ?_⟩
    by_cases x0 : x = 0
    · rw [x0]
      exact zero _
    obtain ⟨⟨v, hv⟩, gen⟩ := finrank_le_one_iff.mp hd
    have read (b : Expn S) (hb : b ∈ t) (b0 : b ≠ 0) :
        Bridge.unitVec b = (Bridge.weight S v)⁻¹ • v := by
      obtain ⟨c, hc⟩ := gen ⟨Bridge.vec b, Submodule.subset_span ⟨b, hb, rfl⟩⟩
      have hc : c • v = Bridge.vec b := congrArg Subtype.val hc
      have pos := Bridge.wt_pos b b0
      rw [← hc, map_smul, smul_eq_mul] at pos
      have c0 : c ≠ 0 := left_ne_zero_of_mul pos.ne'
      rw [Bridge.unitVec, ← hc, map_smul, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ c0, one_mul]
    refine Bridge.ray_of_segment a a x a0 a0 x0 ?_
    rw [read x hx x0, ← read a ha a0]
    exact left_mem_segment ℚ _ _
  · refine ⟨2, by decide, fun x hx => ?_⟩
    rw [show x = 0 by by_contra x0; exact h ⟨x, hx, x0⟩]
    exact zero _

/-- The bound for a list with common denominator `Δ`, if a power of `s(x)` is a product of powers of `p` and `q` for every `x ∈ supp Δ`. -/
theorem linear_of_rays {S : Alphabet} {E I : Type} [Field E] [NumberField E] [Fintype I] {L : ArticleI.Labels}
    (hs : PrimeSet S) (A : I → L → RowRing S) (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (Δ : MvPolynomial S K) (unit : constantCoeff Δ = 1) (div : ∀ i j, den i j ∣ Δ)
    {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (common : ¬ p.Coprime q) (ray : ∀ x ∈ Δ.support, Denominator.Ray p q (index S x))
    {α : K} (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    Effective.StrictLocalBound φ (fun i => I4Base.Operators.action hs (A i)) α := by
  choose N clear using fun i j => Symbols.clear_of_dvd (eq i j) (div i j)
  have dn : Δ ≠ 0 := by
    rintro rfl
    rw [map_zero] at unit
    exact zero_ne_one unit
  let a : ∀ i, Effective.Data S (I4Base.Operators.action hs (A i)) := fun i =>
    ⟨L, Δ, by rw [unit]; exact one_ne_zero, N i, I4Base.Operators.action_clear hs (A i) Δ (N i) (clear i), A i, clear i⟩
  have sol (i : I) : SolutionOn S (I4Base.Operators.action hs (A i)) := by
    refine ⟨hs, I4Base.Operators.action_zero hs (A i), Δ, dn, ?_⟩
    rw [I4Base.Operators.action_clear hs (A i) Δ (N i) (clear i)]
    exact expressionAllowed hs (N i)
  obtain ⟨C, hC, cone⟩ := Denominator.supportOfDenominator a fun _ => ray
  exact linear_of_common_factor hs sol v φ nz lt hp hq common hC a cone

/-- **After Corollary 8.3**: "When [...] the two bases `s(a_1)`, `s(a_2)` share a prime factor, the proof gives the linear lower bound
`|R(y)|_v ≥ exp(-C_1 h)`." The list and `Δ` are those of Corollary 8.3, and `a_1`, `a_2` are exponent vectors that generate a cone containing
`supp Δ`: a positive multiple of every `x ∈ supp Δ` is `i a_1 + j a_2` with `i, j ≥ 0`. Uses: none.
Difference: `a_1`, `a_2` need not be primitive or extreme. -/
theorem linear_of_two_bases {S : Alphabet} {E I : Type} [Field E] [NumberField E] [Fintype I] {L : ArticleI.Labels}
    (hs : PrimeSet S) (A : I → L → RowRing S) (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (Δ : MvPolynomial S K) (unit : constantCoeff Δ = 1) (div : ∀ i j, den i j ∣ Δ)
    {a₁ a₂ : Expn S} (ne₁ : a₁ ≠ 0) (ne₂ : a₂ ≠ 0) (cone : ∀ x ∈ Δ.support, ∃ m i j : ℕ, m ≠ 0 ∧ m • x = i • a₁ + j • a₂)
    {ℓ : ℕ} (prime : ℓ.Prime) (dvd₁ : ℓ ∣ index S a₁) (dvd₂ : ℓ ∣ index S a₂)
    {α : K} (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    Effective.StrictLocalBound φ (fun i => I4Base.Operators.action hs (A i)) α :=
  linear_of_rays hs A den num eq Δ unit div (Bridge.idx_lt hs a₁ ne₁) (Bridge.idx_lt hs a₂ ne₂)
    (Nat.not_coprime_of_dvd_of_dvd prime.one_lt dvd₁ dvd₂) (fun x hx => by
      obtain ⟨m, i, j, hm, e⟩ := cone x hx
      exact ⟨m, i, j, hm, by rw [← Bridge.scale, e, indexAdd, Bridge.scale, Bridge.scale]⟩) v φ nz lt

/-- **After Corollary 8.3**: "When `supp Δ` spans one dimension [...] the proof gives the linear lower bound `|R(y)|_v ≥ exp(-C_1 h)`."
The list and `Δ` are those of Corollary 8.3, with dimension at most one. Uses: none. -/
theorem linear_of_dim_one {S : Alphabet} {E I : Type} [Field E] [NumberField E] [Fintype I] {L : ArticleI.Labels}
    (hs : PrimeSet S) (A : I → L → RowRing S) (den num : I → L → MvPolynomial S K)
    (eq : ∀ i j, (den i j : RowRing S) * A i j = num i j)
    (Δ : MvPolynomial S K) (unit : constantCoeff Δ = 1) (div : ∀ i j, den i j ∣ Δ)
    (hd : Module.finrank ℚ (Submodule.span ℚ (CandidateI.Width.vec '' (Δ.support : Set (Expn S)))) ≤ 1)
    {α : K} (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    Effective.StrictLocalBound φ (fun i => I4Base.Operators.action hs (A i)) α := by
  obtain ⟨p, hp, ray⟩ := one_ray hs Δ.support hd
  exact linear_of_rays hs A den num eq Δ unit div hp hp (by rw [Nat.coprime_self]; omega) ray v φ nz lt

/-! ### After Proposition 16.1 -/

/-- **After Proposition 16.1**: for the box `C = {a : a_p < N_p}`, the number of `a` with `a + E_D ⊆ C` is `∏_p max(0, N_p - deg_{X_p} D)`.
With the rank `|C| - |C ⊖ E_Δ|` of the proposition this is the printed formula for a box. Uses: none. -/
theorem card_erode_box {S : Alphabet} (N : S → ℕ) (C : I4Base.Region S) (hC : ∀ a, a ∈ C ↔ ∀ p, a p < N p) (D : MvPolynomial S K) :
    C.card = ∏ p, N p ∧ (I4Base.Erode C D).card = ∏ p, (N p - D.degreeOf p) := by
  have count (M : S → ℕ) (B : I4Base.Region S) (hB : ∀ a, a ∈ B ↔ ∀ p, a p < M p) : B.card = ∏ p, M p := by
    rw [← I4Base.gridCard M, ← Fintype.card_of_subtype B hB]
  refine ⟨count N C hC, count _ _ fun a => ?_⟩
  rw [I4Base.Erode, mem_filter, hC]
  constructor
  · rintro ⟨inside, h⟩ p
    have pos : 0 < N p - a p := Nat.sub_pos_of_lt (inside p)
    have deg : D.degreeOf p < N p - a p := (degreeOf_lt_iff pos).mpr fun m hm => by
      have := (hC _).mp (h m hm) p
      rw [Finsupp.add_apply] at this
      omega
    omega
  · intro h
    refine ⟨fun p => by have := h p; omega, fun b hb => (hC _).mpr fun p => ?_⟩
    have := h p
    have := monomial_le_degreeOf p hb
    rw [Finsupp.add_apply]
    omega

/-- **After Proposition 16.1**: "In particular a two by two box has rank three both for `1 - X - Y` and for `(1 - X)(1 - Y)`": here the rank is
the number `|C| - |C ⊖ E_Δ|` of the proposition. Uses: none. -/
theorem two_by_two {S : Alphabet} {x y : S} (ne : x ≠ y) (all : ∀ p, p = x ∨ p = y) (C : I4Base.Region S) (hC : ∀ a, a ∈ C ↔ ∀ p, a p < 2)
    (D : MvPolynomial S K) (hD : D = 1 - X x - X y ∨ D = (1 - X x) * (1 - X y)) : C.card - (I4Base.Erode C D).card = 3 := by
  let e : S → S →₀ ℕ := fun p => Finsupp.single p 1
  have same (p : S) : e p p = 1 := Finsupp.single_eq_same
  have other {p q : S} (h : p ≠ q) : e p q = 0 := Finsupp.single_eq_of_ne h.symm
  obtain ⟨c, hc⟩ : ∃ c : K, D = 1 - monomial (e x) 1 - monomial (e y) 1 + monomial (e x + e y) c := by
    have prod : (X x * X y : MvPolynomial S K) = monomial (e x + e y) 1 := by
      change monomial (e x) (1 : K) * monomial (e y) 1 = _
      rw [monomial_mul_monomial, one_mul]
    rcases hD with rfl | rfl
    · exact ⟨0, by rw [monomial_zero, add_zero]; rfl⟩
    · refine ⟨1, ?_⟩
      rw [← prod]
      change _ = 1 - X x - X y + X x * X y
      ring
  have coefficient (m : S →₀ ℕ) : D.coeff m =
      (if 0 = m then 1 else 0) - (if e x = m then 1 else 0) - (if e y = m then 1 else 0) + if e x + e y = m then c else 0 := by
    rw [hc]
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_monomial]
  have differ {a b : S →₀ ℕ} (p : S) (h : a p ≠ b p) : a ≠ b := fun h' => h (by rw [h'])
  have degree (p : S) : D.degreeOf p = 1 := by
    rw [degreeOf_eq_sup]
    refine le_antisymm (Finset.sup_le fun m hm => ?_) ?_
    · rw [mem_support_iff, coefficient] at hm
      by_contra! big
      have h0 : (0 : S →₀ ℕ) ≠ m := differ p (by rw [Finsupp.zero_apply]; omega)
      have le (q : S) : e q p ≤ 1 := by
        by_cases h : q = p
        · rw [h, same]
        · rw [other h]
          exact Nat.zero_le 1
      have h1 : e x ≠ m := differ p (by have := le x; omega)
      have h2 : e y ≠ m := differ p (by have := le y; omega)
      have h3 : e x + e y ≠ m := differ p (by
        rw [Finsupp.add_apply]
        rcases all p with rfl | rfl
        · rw [same, other ne.symm]
          omega
        · rw [same, other ne]
          omega)
      exact hm (by simp [h0, h1, h2, h3])
    · have mem : e p ∈ D.support := by
        have h0 : (0 : S →₀ ℕ) ≠ e p := differ p (by rw [Finsupp.zero_apply, same]; omega)
        rw [mem_support_iff, coefficient, ite_eq_right h0]
        rcases all p with rfl | rfl
        · have h2 : e y ≠ e p := differ y (by rw [same, other ne]; omega)
          have h3 : e p + e y ≠ e p := differ y (by rw [Finsupp.add_apply, same, other ne]; omega)
          simp [h2, h3]
        · have h1 : e x ≠ e p := differ x (by rw [same, other ne.symm]; omega)
          have h3 : e x + e p ≠ e p := differ x (by rw [Finsupp.add_apply, same, other ne.symm]; omega)
          simp [h1, h3]
      exact (same p).symm.le.trans (Finset.le_sup (f := fun m : S →₀ ℕ => m p) mem)
  obtain ⟨all_points, inner⟩ := card_erode_box (fun _ => 2) C hC D
  have two : Fintype.card S = 2 := by
    rw [← Finset.card_univ, show (Finset.univ : Finset S) = {x, y} from Finset.ext fun p => by simpa using all p, Finset.card_pair ne]
  have one : (I4Base.Erode C D).card = ∏ _p : S, 1 := inner.trans (Finset.prod_congr rfl fun p _ => by rw [degree p])
  rw [all_points, one, Finset.prod_const, Finset.prod_const, Finset.card_univ, two]
  norm_num

/-- A box contains the lattice points of its convex hull. -/
theorem box_saturated {S : Alphabet} (N : S → ℕ) (C : I4Base.Region S) (hC : ∀ a, a ∈ C ↔ ∀ p, a p < N p) : I4Base.Saturated C := by
  intro a ha
  have inside : ArticleI.ConvexSupport.realIndex a ∈ Set.Iic fun p : S => (N p : ℝ) - 1 := by
    refine convexHull_min ?_ (convex_Iic _) ha
    rintro _ ⟨b, hb, rfl⟩ p
    have h : b p + 1 ≤ N p := (hC b).mp hb p
    have h' : ((b p : ℕ) : ℝ) + 1 ≤ N p := by exact_mod_cast h
    change ((b p : ℕ) : ℝ) ≤ _
    linarith
  refine (hC a).mpr fun p => ?_
  have h : ((a p : ℕ) : ℝ) ≤ (N p : ℝ) - 1 := inside p
  have h' : ((a p : ℕ) : ℝ) < N p := by linarith
  exact_mod_cast h'

open I4Base I4Base.Operators CandidateI.Thin.Final CandidateI.Thin.Cons CandidateI.BridgeGrid in
/-- **After Proposition 16.1**: "For a box of positive side lengths `N_p` this gives `∏_p N_p - ∏_p max(0, N_p - deg_{X_p} Δ)`" for the
transcendence degree of the translates `F_B(z^{s(a)})`, `a_p < N_p`. `B` and `Δ` are those of the proposition.
First clause: functions, over `k(z)` for every field `k ⊇ K`. Second clause: values at every contracting place, when the support of `Δ` spans at
most two dimensions or `B` has a finite trace at a prime. Uses: none.
Difference: the two other cases of the proposition, (PS) and one entry at `ι`, follow in the same way from `card_erode_box`; zero sides are allowed. -/
theorem box_rank {S : Alphabet} {L : ArticleI.Labels} {A : L → MvPolynomial S K} {B : L → RowRing S} {Δ : MvPolynomial S K}
    (hs : PrimeSet S) (unit : constantCoeff Δ = 1) (num : ∀ j, (Δ : RowRing S) * B j = A j) (red : Reduced Δ A)
    (N : S → ℕ) (C : Region S) (hC : ∀ a, a ∈ C ↔ ∀ p, a p < N p) :
    (∀ (k : Type) [Field k] [Algebra K k],
      letI : Algebra (Functional.Rat k) (LaurentSeries k) := CoeffExtension.rationalLaurent.toAlgebra
      Algebra.trdeg (Functional.Rat k) (IntermediateField.adjoin (Functional.Rat k)
          (Set.range fun a : C => (Functional.formalMap (translates C (action hs B) a) : LaurentSeries k))) =
        ((∏ p, N p - ∏ p, (N p - Δ.degreeOf p) : ℕ) : Cardinal)) ∧
    ((Module.finrank ℚ (CandidateI.Width.diffSpan Δ) ≤ 2 ∨ ∃ p : ℕ, p.Prime ∧ (trace (fun _ : Unit => B) p).Finite) →
      ∀ (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E) (φ : K →+* I4Descenso.evaluationField v) (α : K), α ≠ 0 → ‖φ α‖ < 1 →
        letI := φ.toAlgebra
        ∃ y : C → I4Descenso.evaluationField v, (∀ a, Absolute φ (φ α) (translates C (action hs B) a) (y a)) ∧
          Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = ((∏ p, N p - ∏ p, (N p - Δ.degreeOf p) : ℕ) : Cardinal)) := by
  have sat := box_saturated N C hC
  obtain ⟨all, kept⟩ := card_erode_box N C hC Δ
  constructor
  · intro k _ _
    have h := (CandidateI.GridConvex.grid_convex_functions hs unit num red sat (Finset.Subset.refl C) k).1
    rw [all, kept] at h
    exact h
  · intro case E _ _ v φ α nz lt
    obtain ⟨y, abs, h, -⟩ := CandidateI.GridConvex.grid_convex hs unit num red sat (Finset.Subset.refl C) case E v φ α nz lt
    rw [all, kept] at h
    exact ⟨y, abs, h⟩

end
end CandidateI.Text.Linear
