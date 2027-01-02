import CandidateI.SparsePlaceFirst

/-!
# Corollary `sp:finite` of Article I: no relations, and the lower bound, at a contracting place

Article I, `papers/I/sparse.tex`, end of the proof of Theorem `sp:t` and proof of Corollary
`sp:finite`. The identity `Q P(α, Y) = W(Y) V(Y)` is the stable one (`Boxes.eventualExact`); it is
evaluated at `g(α)` in the field of the place, with `|Q|_v ≥ Q⁻¹`, `|q₀|_v ≤ q₀` and the bound for
`V(g(α))` from the integrality of `V`.

* `scaleFree`: the lower bound `|A(ξ)|_v ≥ exp(-C N)` at every large scale `H`;
* `noRelation`: `A(ξ) ≠ 0` for every nonzero polynomial `A` over the number field;
* `measure`: `log |A(ξ)|_v ≥ -C h exp(C (log h)^{1-η})`, the constants chosen before the degree.

`LogInput S` is the input (b) of the paper (the linear forms in the logarithms of the primes of
`S`), in the form used by the stable proof.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.SparsePlace
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter NumberField MvPolynomial Asymptotics
open I4Dispersa.Boxes
open I4Base.First (Box limit limitBounds eventualLe chooseH growH tune)
open scoped Classical

variable {E J F : Type} [Field E] [NumberField E] [Fintype J] [NormedField F] [CompleteSpace F]
  {S : Alphabet} {B : J → MvPowerSeries S E} {m d H q D u : ℕ}

/-! ### Values of the cofactor -/

omit [CompleteSpace F] in
theorem valBound {R : ℕ} {τ : E →+* F} (l : LocalAt τ) {V : MvPolynomial (Fin R) E} {L G : ℝ}
    (hL : 0 ≤ L) (t : V.totalDegree ≤ d) (b : PolyHouse V L) (y : Fin R → F)
    (g : ∀ j, ‖y j‖ ≤ G) :
    ‖eval₂Hom τ y V‖ ≤ exp (L + d * log (max 1 G) + log ((M R d : ℝ) + 1)) := by
  have p : 1 ≤ max 1 G := le_max_left _ _
  rw [← polyRec V t, poly, map_sum]
  refine (norm_sum_le _ _).trans ?_
  apply le_trans (b := ∑ _ : Mon R d, exp L * (max 1 G) ^ d)
  · refine sum_le_sum fun i _ => ?_
    rw [eval₂Hom_monomial, norm_mul]
    refine mul_le_mul (l.upper _ L hL (b i.val)) ?_ (norm_nonneg _) (exp_pos _).le
    rw [Finsupp.prod, norm_prod]
    apply le_trans (b := ∏ j ∈ i.val.support, (max 1 G) ^ (i.val j))
    · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((g j).trans (le_max_right _ _)) _
    · rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ p i.property
  · rw [sum_const, card_univ, cardMon, nsmul_eq_mul, Real.exp_add, Real.exp_add,
      Real.exp_nat_mul, Real.exp_log (by linarith : 0 < max 1 G), Real.exp_log (by positivity)]
    nlinarith [mul_nonneg (exp_pos L).le (pow_nonneg (by linarith : 0 ≤ max 1 G) d)]

omit [CompleteSpace F] in
theorem valSmall {p₀ : ℕ} (s : Scheme S p₀) (t u : ℕ) {A : ℝ} (a : 0 ≤ A) {b : ℝ} (hb : 0 ≤ b)
    (G : ℝ) {τ : E →+* F} (l : LocalAt τ) :
    ∃ f : ℕ → ℝ, f =o[atTop] (fun H => (H : ℝ)) ∧ ∀ H R,
      R ≤ t * I4Base.Moduli.period (s.m H) ^ S.card →
      ∀ (V : MvPolynomial (Fin R) E) (L : ℝ), 0 ≤ L →
      V.totalDegree ≤ degree A u R → PolyHouse V (L + b) →
      ∀ y : Fin R → F, (∀ j, ‖y j‖ ≤ G) → ‖eval₂Hom τ y V‖ ≤ exp (L + f H) := by
  obtain ⟨f, o, h⟩ := upperM s t u a
  have q := (tinyLittle s (beforeSmall s t a u) (fun _ => Nat.cast_nonneg _)).const_mul_left
    (log (max 1 G))
  have c := tinyLittle s (tinyConst (growNat s) |b|) (fun _ => abs_nonneg _)
  refine ⟨_, (c.add q).add o, ?_⟩
  intro H R r V L hL de p y g
  refine (valBound l (add_nonneg hL hb) de p y g).trans (exp_le_exp.mpr ?_)
  have le : degree A u R ≤ before S t A u (s.m H) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r) (by positivity))
  have z := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr le : (degree A u R : ℝ) ≤ _)
    (log_nonneg (le_max_left (1 : ℝ) G))
  linarith [le_abs_self b, h H R r]

/-! ### The identity at the place -/

section Identity
variable [NeZero m] {δ ε κ G A Eb b C₂ : ℝ} {τ : E →+* F} {α : E} {β : J → E}
  {P : SectionBasis B m d}

omit [CompleteSpace F] in
theorem evalIdentity (P : SectionBasis B m d) (τ : E →+* F) (α : E)
    (x : Idx P.R q H m → ℤ) (D : ℕ) :
    eval₂Hom τ (value (cols P) (lowerCut H m) τ α) (evalP P.res D α x) =
      (D : F) ^ H * evaluation P H τ α (time P.res) expo x := by
  rw [evalP_eq, map_mul, eval₂Hom_C, map_pow, map_natCast, map_sum, evaluation, plug]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [eval₂Hom_monomial, map_mul, map_pow, map_intCast, Finsupp.prod]
  ring

omit [CompleteSpace F] in
/-- `Q Z(α) = W(g(α)) V(g(α))` with `|Q|_v ≥ Q⁻¹`. -/
theorem Strong.exactBound (l : LocalAt τ) (h : Strong P H q δ ε κ τ α) (dp : 0 < D) {v : ℕ} {Y : ℝ}
    {W : MvPolynomial (Fin P.R) E} (ex : Boxes.Exact P.res H q v D α (ε * m) Y W) :
    ∃ V : MvPolynomial (Fin P.R) E, V.totalDegree ≤ q - v ∧ PolyHouse V Y ∧
      exp (-((κ + 1) * limit H m δ + H * log D)) ≤
        ‖eval₂Hom τ (value (cols P) (lowerCut H m) τ α) W‖ *
          ‖eval₂Hom τ (value (cols P) (lowerCut H m) τ α) V‖ := by
  obtain ⟨x, V, f, deg, house, e⟩ := Boxes.toBox P ex
  rw [← evalP_eq] at e
  have a := congrArg (eval₂Hom τ (value (cols P) (lowerCut H m) τ α)) e
  rw [evalIdentity, map_mul] at a
  refine ⟨V, deg, house, ?_⟩
  have dr : (0 : ℝ) < D := by exact_mod_cast dp
  have n : exp (-(H * log D)) ≤ ‖(D : F) ^ H‖ := by
    rw [exp_neg, exp_nat_mul, exp_log dr, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr dr.le) (l.nat_lower D dp) _
  rw [← norm_mul, ← a, norm_mul, neg_add, exp_add, mul_comm]
  exact mul_le_mul n (h _ _ _ f) (exp_pos _).le (norm_nonneg _)

omit [NeZero m] [NumberField E] [CompleteSpace F] in
theorem evalW (ev : Evaluated P (lowerCut H m) τ α β G) (q u : ℕ) (A : MvPolynomial J E) :
    eval₂Hom τ (value (cols P) (lowerCut H m) τ α)
      (transformed q u (shift B (lowerCut H m) α β) P.J A) =
        (q : F) ^ u * eval₂Hom τ (xi B τ α β) A := by
  let g := value (cols P) (lowerCut H m) τ α
  let a := affineVars (shift B (lowerCut H m) α β) P.J
  have t : (eval₂Hom τ g).comp (aeval a).toRingHom = eval₂Hom τ (xi B τ α β) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
    simp [a, affineVars, linearForm, g, ev.2 i]
  rw [transformed, map_mul, eval₂Hom_C, map_pow, map_natCast]
  exact congrArg ((q : F) ^ u * ·) (DFunLike.congr_fun t A)

omit [CompleteSpace F] in
theorem Strong.witness (l : LocalAt τ) (h : Strong P H (degree A u P.R) δ ε κ τ α) (dp : 0 < D)
    (ev : Evaluated P (lowerCut H m) τ α β G) (w : Witness P H D u α β A ε C₂ Eb b)
    {R₀ : MvPolynomial J E} {L T : ℝ} (nz : R₀ ≠ 0) (deg : R₀.totalDegree ≤ u)
    (le : L ≤ H / A) (house : ∀ i ∈ R₀.support, IntegralHouse (R₀.coeff i) L)
    (vv : ∀ V : MvPolynomial (Fin P.R) E, V.totalDegree ≤ degree A u P.R →
      PolyHouse V (C₂ * H - L + b) →
      ‖eval₂Hom τ (value (cols P) (lowerCut H m) τ α) V‖ ≤ exp (C₂ * H - L + T)) :
    exp (-((κ + 1) * limit H m δ + H * log D + Eb + (C₂ * H - L + T))) ≤
      ‖eval₂Hom τ (xi B τ α β) R₀‖ := by
  obtain ⟨q, _, qle, t⟩ := w
  obtain ⟨V, vd, vh, r⟩ := h.exactBound l dp (t R₀ L nz deg le house)
  rw [evalW ev, norm_mul, norm_pow] at r
  rw [Nat.cast_pow] at qle
  have qn : ‖(q : F)‖ ^ u ≤ exp Eb :=
    (pow_le_pow_left₀ (norm_nonneg _) (by simpa using Nat.norm_cast_le (α := F) q) u).trans qle
  have v := vv V (vd.trans (Nat.sub_le _ _)) vh
  have a := r.trans (mul_le_mul (mul_le_mul_of_nonneg_right qn (norm_nonneg _))
    v (norm_nonneg _) (by positivity))
  rw [show -((κ + 1) * limit H m δ + H * log D + Eb + (C₂ * H - L + T)) =
    -((κ + 1) * limit H m δ + H * log D) - Eb - (C₂ * H - L + T) by ring, exp_sub, exp_sub,
    div_le_iff₀ (exp_pos _), div_le_iff₀ (exp_pos _)]
  exact a.trans_eq (by ring)

end Identity

/-! ### The scale -/

section Scale
variable [Nonempty J] {τ : E →+* F} {α : E}

theorem measureScale {p₀ : ℕ} {ε κ : ℝ} (w : Model B) (hs : PrimeSet S) (hp : p₀.Prime)
    (out : p₀ ∉ S) (logs : LogInput S) (ind : IndependentClasses B) (l : LocalAt τ)
    (ep : 0 < ε) (kp : 0 < κ) (eq : ‖τ α‖ = exp (-κ))
    (small : 3 * (nEmb E : ℝ) * ε < κ) (β : J → E) :
    ∃ (δ A C : ℝ) (s : Scheme S p₀), 0 < δ ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ u : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (R₀ : MvPolynomial J E) (L : ℝ), R₀ ≠ 0 →
        R₀.totalDegree ≤ u → 0 ≤ L → L ≤ H / A →
        (∀ i ∈ R₀.support, IntegralHouse (R₀.coeff i) L) →
        exp (-(C * limit H (s.m H) δ)) ≤ ‖eval₂Hom τ (xi B τ α β) R₀‖ := by
  have inside : ‖τ α‖ < 1 := eq.trans_lt (exp_lt_one_iff.mpr (by linarith))
  obtain ⟨δ, dp, s, _, contact⟩ := w.degreeContact hs hp out logs ind
  obtain ⟨G, _, evs⟩ := evaluated w hs s l inside β
  obtain ⟨D, C, Dp, Dc, al⟩ := finiteSized ({α} : Finset E)
  obtain ⟨k⟩ := costs E
  have Dr : (0 : ℝ) < D := by exact_mod_cast Dp
  obtain ⟨C₂, eC₂⟩ : ∃ C₂ : ℝ, C₂ = max 0 (log C) + 1 := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A : ℝ, A = max 1 (4 * dim E * (C₂ + 1) / ε + 1) := ⟨_, rfl⟩
  have c1 : 1 ≤ C₂ := by linarith [le_max_left (0 : ℝ) (log C)]
  have cl : log C < C₂ := by linarith [le_max_right (0 : ℝ) (log C)]
  have c : 0 ≤ C₂ := by linarith
  have a : 1 ≤ A := eA ▸ le_max_left _ _
  have ap := zero_le_one.trans a
  have lD : log D ≤ C₂ := (log_le_log Dr Dc).trans cl.le
  have bn : 0 ≤ k.B + log 2 := add_nonneg k.bp (log_nonneg (by norm_num))
  refine ⟨δ, A, κ + 1 + C₂ + C₂ + 2, s, dp, a, by positivity, fun u => ?_⟩
  obtain ⟨_, _, ct⟩ := contact A ap u
  obtain ⟨Eb, eo, wit⟩ := Boxes.eventualExact w hs s β k Dp Dc (al α (by simp)) a ep c cl
    (by rw [eA]; exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)) u
  obtain ⟨T, ts, v⟩ := valSmall s (Fintype.card J) u ap bn G l
  filter_upwards [ct, wit, evs, s.good 1 one_pos,
    uniformFirst w hs s dp ep kp l eq small (beforeSmall s (Fintype.card J) ap u),
    eventualLe eo, eventualLe ts, s.limits 1 dp]
    with H j z ev good strong e t lim R₀ L nz deg lp le house
  obtain ⟨_, _, _, P, holds, _⟩ := j
  let : NeZero (s.m H) := ⟨good.pos.ne'⟩
  have ub : degree A u P.R ≤ before S (Fintype.card J) A u (s.m H) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr P.count) (by positivity))
  have st : Strong P H (degree A u P.R) δ ε κ τ α := strong P _ ub holds (ev P)
  have Hn : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have L0 : 0 ≤ C₂ * H - L := by
    have h1 : (H : ℝ) / A ≤ H := div_le_self Hn a
    nlinarith
  have y := st.witness l Dp (ev P) (z P) nz deg le house (T := T H)
    (fun V vd vh => v H P.R P.count V _ L0 vd vh _ (fun j => ((ev P).1 j).2))
  refine le_trans (exp_le_exp.mpr ?_) y
  have n : (H : ℝ) ≤ limit H (s.m H) δ := by exact_mod_cast (limitBounds lim).1
  have h1 := mul_le_mul_of_nonneg_left lD Hn
  nlinarith only [e, t, n, lp, h1, mul_le_mul_of_nonneg_left n c]

/-- **The lower bound at every large scale**, at the place. -/
theorem scaleFree (w : Model B) (hs : PrimeSet S) (logs : LogInput S) (ind : IndependentClasses B)
    (l : LocalAt τ) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → E) :
    ∃ (δ A C : ℝ) (p₀ : ℕ) (s : Scheme S p₀), 0 < δ ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ u : ℕ, ∀ᶠ H : ℕ in atTop, ∀ (R₀ : MvPolynomial J E) (L : ℝ), R₀ ≠ 0 →
        R₀.totalDegree ≤ u → 0 ≤ L → L ≤ H / A →
        (∀ i ∈ R₀.support, IntegralHouse (R₀.coeff i) L) →
        exp (-(C * limit H (s.m H) δ)) ≤ ‖eval₂Hom τ (xi B τ α β) R₀‖ := by
  obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  have out : p ∉ S := fun h => (Nat.not_succ_le_self _) (hp.trans (le_sup (f := id) h))
  have a : 0 < ‖τ α‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr nz)
  let κ := -log ‖τ α‖
  have kp : 0 < κ := neg_pos.mpr (log_neg a disc)
  have eq : ‖τ α‖ = exp (-κ) := by rw [show -κ = log ‖τ α‖ by simp [κ], exp_log a]
  let ε := κ / (3 * nEmb E + 1)
  have ep : 0 < ε := by unfold ε; positivity
  have small : 3 * (nEmb E : ℝ) * ε < κ := by
    unfold ε
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨δ, A, C, s, h⟩ := measureScale w hs pr out logs ind l ep kp eq small β
  exact ⟨δ, A, C, p, s, h⟩

/-- **No relation over the number field**, at the place. -/
theorem noRelation (w : Model B) (hs : PrimeSet S) (logs : LogInput S) (ind : IndependentClasses B)
    (l : LocalAt τ) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → E)
    (R₀ : MvPolynomial J E) (ne : R₀ ≠ 0) : eval₂Hom τ (xi B τ α β) R₀ ≠ 0 := by
  obtain ⟨δ, A, C, p, s, _, ap, _, b⟩ := scaleFree w hs logs ind l nz disc β
  obtain ⟨D, X, dp, x, h⟩ := finiteSized (R₀.support.image (fun i => R₀.coeff i))
  have xp : 1 ≤ X := (show (1 : ℝ) ≤ D by exact_mod_cast dp).trans x
  let G := MvPolynomial.C (D : E) * R₀
  have gn : G ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ (C_injective J E)).mpr
    (Nat.cast_ne_zero.mpr dp.ne')) ne
  have k (i) (t : i ∈ G.support) : IntegralHouse (G.coeff i) (log X) := by
    unfold G at t ⊢
    rw [MvPolynomial.mem_support_iff, coeff_C_mul] at t
    rw [coeff_C_mul]
    obtain ⟨y, e, w⟩ := h _ (mem_image_of_mem _
      (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul t)))
    exact ⟨y, e.symm, fun σ => by rw [exp_log (zero_lt_one.trans_le xp)]; exact w σ⟩
  obtain ⟨H, z, y⟩ := ((b G.totalDegree).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (log X * A)))).exists
  have g := z G (log X) gn le_rfl (log_nonneg xp)
    ((le_div_iff₀ (zero_lt_one.trans_le ap)).mpr y) k
  have q := norm_pos_iff.mp ((exp_pos _).trans_le g)
  unfold G at q
  rw [map_mul] at q
  exact right_ne_zero_of_mul q

/-- **The lower bound (sp:measure) at the place.** The constants `C`, `η` do not depend on the
degree `u`; `h` is any bound for the logarithms of the houses of the coefficients. -/
theorem measure (w : Model B) (hs : PrimeSet S) (logs : LogInput S) (ind : IndependentClasses B)
    (l : LocalAt τ) (nz : α ≠ 0) (disc : ‖τ α‖ < 1) (β : J → E) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ u : ℕ, ∀ᶠ h : ℝ in atTop,
      ∀ R₀ : MvPolynomial J E, R₀ ≠ 0 → R₀.totalDegree ≤ u →
      (∀ i ∈ R₀.support, IntegralHouse (R₀.coeff i) h) →
      -(C * h * exp (C * (log h) ^ (1 - η))) ≤ log ‖eval₂Hom τ (xi B τ α β) R₀‖ := by
  obtain ⟨δ, A, c, p, s, dp, ap, cp, b⟩ := scaleFree w hs logs ind l nz disc β
  obtain ⟨C, η, k, r, t⟩ := tune s dp ap cp
  refine ⟨C, η, k, r, fun u => ?_⟩
  filter_upwards [t, (growH ap).eventually (b u), eventually_ge_atTop (0 : ℝ)]
    with h v g hn R₀ ne deg house
  have le : h ≤ chooseH A h / A := (le_div_iff₀ (zero_lt_one.trans_le ap)).mpr
    (by rw [mul_comm]; exact Nat.le_ceil _)
  have e := g R₀ h ne deg hn le house
  have pos := (exp_pos _).trans_le e
  exact (le_log_iff_exp_le pos).mpr ((exp_le_exp.mpr (neg_le_neg v)).trans e)

end Scale
end CandidateI.SparsePlace
