import CandidateI.SparsePlace

/-!
# Corollary `sp:finite` of Article I: the first coefficient at a contracting place

Article I, `papers/I/sparse.tex`, proof of Corollary `sp:finite` ("apply Lemma `gaplemma` with
`Σ = {v}`, `k = w` and gap `m`"). For the auxiliary series `Z(z) = P(z, g(z))` with integer
coefficients of size at most `e^{εm}` and exponents in `mℤ`, the first nonzero coefficient `z_w`
has `w ≤ N/2` by the contact estimate, and it determines the size of `Z(α)` at the place:
`|Z(α)|_v ≥ exp(-(κ+1)N)` (`uniformFirst`).

The estimate uses the triangle inequality only, so the proof is the same at complex and at finite
places. The contact estimate is applied at an arbitrary complex embedding of the number field; it
is a statement about the coefficients of `Z`, which lie in the number field.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateI.SparsePlace
open ArticleI I4Dispersa I4Base.Reduction Finset Real Filter NumberField
open I4Base.First (Box column auxK Prices prices overhead limit limitBounds priceScale squareBelow
  nearDom farDom finalLoss depth)
open scoped Classical

/-! ### Values of products of series -/

section Cauchy
variable {F : Type} [NormedField F] {α x y : F} {G H : PowerSeries F}

/-- The series `G` converges absolutely at `α` with sum `x`. -/
def Represents (α : F) (G : PowerSeries F) (x : F) : Prop :=
  Summable (fun n => ‖PowerSeries.coeff n G * α ^ n‖) ∧
    HasSum (fun n => PowerSeries.coeff n G * α ^ n) x

theorem Represents.mul [CompleteSpace F] (h : Represents α G x) (g : Represents α H y) :
    Represents α (G * H) (x * y) := by
  let f := fun n => PowerSeries.coeff n G * α ^ n
  let u := fun n => PowerSeries.coeff n H * α ^ n
  have eq (n : ℕ) : PowerSeries.coeff n (G * H) * α ^ n =
      ∑ z ∈ HasAntidiagonal.antidiagonal n, f z.1 * u z.2 := by
    rw [PowerSeries.coeff_mul, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [← HasAntidiagonal.mem_antidiagonal.mp hz, pow_add]
    unfold f u
    ring
  unfold Represents
  simp_rw [eq]
  have s := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 g.1
  refine ⟨s, ?_⟩
  have v := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 g.1
  rw [h.2.tsum_eq, g.2.tsum_eq] at v
  exact v.symm ▸ s.of_norm.hasSum

theorem repsX (α : F) (n : ℕ) : Represents α (PowerSeries.X ^ n) (α ^ n) := by
  have e (k) : PowerSeries.coeff k (PowerSeries.X ^ n : PowerSeries F) * α ^ k =
      if k = n then α ^ n else 0 := by
    by_cases h : k = n <;> simp [PowerSeries.coeff_X_pow, h]
  unfold Represents
  simp_rw [e]
  exact ⟨summable_of_ne_finset_zero (s := {n}) (fun k h => by simp_all), hasSum_ite_eq _ _⟩

variable [CompleteSpace F]

theorem Represents.pow (h : Represents α G x) (n : ℕ) : Represents α (G ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using repsX α 0
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

theorem repsProd {ι : Type} (f : ι → PowerSeries F) (x : ι → F)
    (h : ∀ i, Represents α (f i) (x i)) (s : Finset ι) :
    Represents α (∏ i ∈ s, f i) (∏ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using repsX α 0
  | @insert i t hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact (h i).mul ih

/-- `P(α, x)` for the auxiliary polynomial with exponents `t`, `e` and coefficients `z`. -/
def plug {ι I : Type} [Fintype I] (x : ι → F) (α : F) (t : I → ℕ) (e : I → ι →₀ ℕ) (z : I → ℤ) :
    F :=
  ∑ j, (z j : F) * ((∏ i ∈ (e j).support, x i ^ e j i) * α ^ t j)

end Cauchy

/-! ### The leading term -/

section Dominant
variable {F : Type} [NormedField F] {κ b c : ℝ} {w m N : ℕ}

theorem firstCoeff (z : ℕ → F) (α Z : F) (sum : HasSum (fun i => z i * α ^ i) Z)
    (isol : ∀ i < w + m, i ≠ w → z i = 0)
    {C r : ℝ} (hc : 0 ≤ C) (ha : ‖α‖ < 1) (hr : 0 ≤ r) (lt : r < 1)
    (near : ∀ i ≤ N, ‖z i‖ ≤ C) (far : ∀ i > N, ‖z i * α ^ i‖ ≤ r ^ i) :
    ‖z w‖ * ‖α‖ ^ w - (C * ‖α‖ ^ (w + m) * (1 - ‖α‖)⁻¹ + r ^ (N + 1) * (1 - r)⁻¹) ≤ ‖Z‖ := by
  have h := (sum.sub (hasSum_ite_eq w (z w * α ^ w))).norm_le_of_bounded
    ((majorSum (norm_nonneg α) ha C (w + m)).add (majorSum hr lt 1 (N + 1)))
  have est : ‖Z - z w * α ^ w‖ ≤
      C * ‖α‖ ^ (w + m) * (1 - ‖α‖)⁻¹ + 1 * r ^ (N + 1) * (1 - r)⁻¹ := by
    apply h
    intro i
    have nn (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) : 0 ≤ major a b k i := by
      unfold major
      split <;> positivity
    have h1 := nn C ‖α‖ hc (norm_nonneg _) (w + m)
    have h2 := nn 1 r zero_le_one hr (N + 1)
    by_cases e : i = w
    · subst i
      simpa using add_nonneg h1 h2
    rw [ite_eq_right e, sub_zero]
    by_cases hi : i ≤ N
    · by_cases lo : w + m ≤ i
      · refine le_add_of_le_of_nonneg ?_ h2
        rw [norm_mul, norm_pow, major, ite_eq_left lo]
        exact mul_le_mul_of_nonneg_right (near i hi) (by positivity)
      · rw [isol i (lt_of_not_ge lo) e, zero_mul, norm_zero]
        exact add_nonneg h1 h2
    · refine le_add_of_nonneg_of_le h1 ?_
      rw [major, ite_eq_left (show N + 1 ≤ i by omega), one_mul]
      exact far i (by omega)
  rw [one_mul, norm_sub_rev] at est
  have hle := (norm_sub_norm_le (z w * α ^ w) Z).trans est
  rw [norm_mul, norm_pow] at hle
  linarith

theorem farPoint {α z : F} (kp : 0 < κ) (ck : c ≤ κ / 2) (mn : 16 * (m : ℝ) ≤ N)
    (eq : ‖α‖ = exp (-κ)) {i : ℕ} (np : 0 < N) (h : ‖z‖ ≤ exp (c * m * i / N)) :
    ‖z * α ^ i‖ ≤ exp (-(3 * κ / 4)) ^ i := by
  rw [norm_mul, norm_pow, eq]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
  have l : c * m * i / N ≤ κ / 4 * i := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr np)]
    have t : c * m ≤ κ / 4 * N := by
      nlinarith only [mul_le_mul_of_nonneg_right ck (Nat.cast_nonneg (α := ℝ) m),
        mul_le_mul_of_nonneg_left mn kp.le, mul_nonneg kp.le (Nat.cast_nonneg (α := ℝ) m)]
    linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) i)]
  linarith

/-- The leading term determines the size of the sum. -/
theorem dominant {α Z : F} {z : ℕ → F} (kp : 0 < κ) (bk : b ≤ κ / 2) (ck : c ≤ κ / 2)
    (mn : 16 * (m : ℝ) ≤ N) (np : 0 < N) (wn : w ≤ N / 2) (eq : ‖α‖ = exp (-κ))
    (near : 4 * (1 - ‖α‖)⁻¹ ≤ exp ((κ - b - c) * m))
    (far : 4 * (1 - exp (-(3 * κ / 4)))⁻¹ ≤ exp ((κ / 8) * m))
    (sum : HasSum (fun i => z i * α ^ i) Z) (isol : ∀ i < w + m, i ≠ w → z i = 0)
    (low : exp (-(b * m)) ≤ ‖z w‖) (up : ∀ i ≤ N, ‖z i‖ ≤ exp (c * m))
    (tail : ∀ i > N, ‖z i‖ ≤ exp (c * m * i / N)) : exp (-((κ + 1) * N)) ≤ ‖Z‖ := by
  let r := exp (-(3 * κ / 4))
  have a : ‖α‖ < 1 := eq.trans_lt (exp_lt_one_iff.mpr (by linarith))
  have f : ∀ i > N, ‖z i * α ^ i‖ ≤ r ^ i := fun i h => farPoint kp ck mn eq np (tail i h)
  have t := firstCoeff z α Z sum isol (exp_pos _).le a (exp_pos _).le
    (exp_lt_one_iff.mpr (by linarith : -(3 * κ / 4) < 0)) up f
  have x := nearDom (w := w) _ eq near
  have y := farDom kp bk mn wn _ _ eq rfl far
  have d := mul_le_mul_of_nonneg_right low (pow_nonneg (norm_nonneg α) w)
  have u : ‖z w‖ * ‖α‖ ^ w / 2 ≤ ‖Z‖ := by linarith only [x, y, t, d]
  exact (finalLoss kp bk mn wn np _ eq).trans
    ((div_le_div_of_nonneg_right d (by norm_num)).trans u)

end Dominant

/-! ### The auxiliary series -/

section Auxiliary
variable {E J F I : Type} [Field E] [NumberField E] [Fintype J] [NormedField F] [CompleteSpace F]
  [Fintype I] {S : Alphabet} {B : J → MvPowerSeries S E} {m d H q : ℕ} {ε δ κ : ℝ}
  {P : SectionBasis B m d} {t : I → ℕ} {e : I → Fin P.R →₀ ℕ} {z : I → ℤ}

/-- `Z(α)` at the place. -/
def evaluation (P : SectionBasis B m d) (H : ℕ) (τ : E →+* F) (α : E)
    (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ) : F :=
  plug (value (cols P) (lowerCut H m) τ α) (τ α) t e z

omit [NumberField E] in
/-- `Z(α)` is the sum of the series whose coefficients are those of `Z`, in the number field. -/
theorem evaluation_hasSum {G : ℝ} {τ : E →+* F} {α : E} {β : J → E}
    (h : Evaluated P (lowerCut H m) τ α β G) (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ) :
    HasSum (fun n => τ (PowerSeries.coeff n (auxK (column P (lowerCut H m)) t e z)) * τ α ^ n)
      (evaluation P H τ α t e z) := by
  have rep (j : Fin P.R) : Represents (τ α)
      (PowerSeries.map τ (column P (lowerCut H m) j)) (value (cols P) (lowerCut H m) τ α j) := by
    have eq (n : ℕ) : PowerSeries.coeff n (PowerSeries.map τ (column P (lowerCut H m) j)) *
        τ α ^ n = term (cols P) (lowerCut H m) τ α j n := by
      rw [PowerSeries.coeff_map, I4Base.First.column, PowerSeries.coeff_mk, term]
    unfold Represents
    simp_rw [eq]
    exact ⟨(h.1 j).1, (h.1 j).1.of_norm.hasSum⟩
  have v (j : I) := ((repsProd (fun i => PowerSeries.map τ (column P (lowerCut H m) i) ^ e j i)
    (fun i => value (cols P) (lowerCut H m) τ α i ^ e j i) (fun i => (rep i).pow _)
    (e j).support).mul (repsX (τ α) (t j))).2.mul_left (z j : F)
  refine (hasSum_sum (s := univ) (fun j _ => v j)).congr_fun fun n => ?_
  rw [auxK, map_sum, map_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, map_mul, map_intCast, ← PowerSeries.coeff_map, map_mul,
    map_prod, map_pow, PowerSeries.map_X, mul_assoc]
  simp only [map_pow]

/-- The first coefficient controls the value (the case of one auxiliary polynomial). -/
theorem main {b c : ℝ} {N : ℕ} (f : Box P H q ε t e z) (hs : PrimeSet S) (ct : Holds P H q δ)
    {G : ℝ} {τ : E →+* F} (l : LocalAt τ) {α : E} {β : J → E}
    (ev : Evaluated P (lowerCut H m) τ α β G)
    {a : ℕ} {C : ℝ} (ap : 0 < a) (cp : 0 ≤ C) (v : Prices C a B)
    (ep : 0 < ε) (kp : 0 < κ) (eq : ‖τ α‖ = exp (-κ))
    (be : b = (nEmb E : ℝ) * (3 * ε / 2)) (ce : c = 3 * ε / 2) (one : (1 : ℝ) ≤ nEmb E)
    (bk : b ≤ κ / 2) (ck : c ≤ κ / 2)
    (near : 4 * (1 - ‖τ α‖)⁻¹ ≤ exp ((κ - b - c) * m))
    (far : 4 * (1 - exp (-(3 * κ / 4)))⁻¹ ≤ exp ((κ / 8) * m))
    (lim : N = limit H m δ) (np : 0 < N) (mn : 16 * (m : ℝ) ≤ N)
    (cost : ∀ i ≥ N, overhead C H P.R q i ≤ ε / 4 * m * i / N) :
    exp (-((κ + 1) * N)) ≤ ‖evaluation P H τ α t e z‖ := by
  obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨w, wn, nz, _, iso⟩ := f.order hs ct σ
  unfold I4Base.First.series at nz iso
  simp only [← I4Base.First.transfer] at nz iso
  rw [← lim] at wn
  have em : 0 ≤ ε * m := by positivity
  have np' : (0 : ℝ) < N := Nat.cast_pos.mpr np
  -- the bounds through the index `i ≥ N`
  have pt (i : ℕ) (hi : i ≥ N) (n : ℕ) (hn : n ≤ i) :
      ‖τ (PowerSeries.coeff n (auxK (column P (lowerCut H m)) t e z))‖ ≤ exp (c * m * i / N) ∧
      (PowerSeries.coeff n (auxK (column P (lowerCut H m)) t e z) ≠ 0 →
        exp (-(nEmb E * (ε * m + ε / 4 * m * i / N) + ε / 4 * m * i / N)) ≤
          ‖τ (PowerSeries.coeff n (auxK (column P (lowerCut H m)) t e z))‖) := by
    obtain ⟨D, dp, dT, h⟩ := f.through ap cp v (cost i hi)
    have T0 : 0 ≤ ε / 4 * m * i / N := by positivity
    obtain ⟨up, low⟩ := l.cleared (add_nonneg em T0) dp dT (h n hn)
    refine ⟨up.trans (exp_le_exp.mpr ?_), low⟩
    have r1 : ε * m ≤ ε * m * i / N := by
      rw [le_div_iff₀ np']
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) em
    have e1 : c * m * i / N = ε * m * i / N + ε / 4 * m * i / N + ε / 4 * m * i / N := by
      rw [ce]
      ring
    linarith
  have cancel (x : ℝ) : x * (N : ℝ) / N = x := mul_div_cancel_right₀ _ np'.ne'
  refine dominant (z := fun n => τ (PowerSeries.coeff n (auxK (column P (lowerCut H m)) t e z)))
    kp bk ck mn np wn eq near far (evaluation_hasSum ev t e z) (fun i hi ne => ?_) ?_
    (fun i hi => ?_) (fun i hi => (pt i hi.le i le_rfl).1)
  · rw [(map_eq_zero σ).mp (iso i hi ne), map_zero]
  · have h := (pt N le_rfl w (by omega)).2 ((map_ne_zero σ).mp nz)
    rw [cancel] at h
    refine le_trans (exp_le_exp.mpr ?_) h
    rw [be]
    nlinarith only [mul_le_mul_of_nonneg_right one em]
  · have h := (pt N le_rfl i hi).1
    rwa [cancel] at h

/-- The lower bound for every auxiliary polynomial. -/
def Strong (P : SectionBasis B m d) (H q : ℕ) (δ ε κ : ℝ) (τ : E →+* F) (α : E) : Prop :=
  ∀ {I : Type} [Fintype I] (t : I → ℕ) (e : I → Fin P.R →₀ ℕ) (z : I → ℤ),
    Box P H q ε t e z → exp (-((κ + 1) * limit H m δ)) ≤ ‖evaluation P H τ α t e z‖

/-- **The first coefficient at the place**, for all large `H` and all auxiliary polynomials. -/
theorem uniformFirst {p₀ : ℕ} (w : Model B) (hs : PrimeSet S) (s : Scheme S p₀) (dp : 0 < δ)
    (ep : 0 < ε) (kp : 0 < κ) {τ : E →+* F} (l : LocalAt τ) {α : E} (eq : ‖τ α‖ = exp (-κ))
    (small : 3 * (nEmb E : ℝ) * ε < κ) {q : ℕ → ℕ} (qs : Subpower s.m q) :
    ∀ᶠ H in atTop, ∀ P : SectionBasis B (s.m H) w.d, ∀ u ≤ q H,
    Holds P H u δ → ∀ {G : ℝ} {β : J → E},
    Evaluated P (lowerCut H (s.m H)) τ α β G → Strong P H u δ ε κ τ α := by
  let c := 3 * ε / 2
  let b := (nEmb E : ℝ) * c
  have one : (1 : ℝ) ≤ nEmb E := by
    obtain ⟨σ⟩ : Nonempty (E →+* ℂ) := inferInstance
    exact_mod_cast (show 1 ≤ nEmb E from Fintype.card_pos_iff.mpr ⟨σ.toRatAlgHom⟩)
  have bk : b < κ / 2 := by unfold b c; linarith
  have ck : c ≤ κ / 2 := (le_mul_of_one_le_left (by unfold c; positivity) one).trans bk.le
  have x := tendsto_exp_atTop.comp (s.grow.const_mul_atTop (show 0 < κ - b - c by linarith))
  have y := tendsto_exp_atTop.comp (s.grow.const_mul_atTop (show 0 < κ / 8 by positivity))
  obtain ⟨a, C, ap, cp, v⟩ := prices w hs
  have z := priceScale s dp cp (show 0 < ε / 4 by positivity) (s.costSmall (Fintype.card J)) qs
  filter_upwards [x.eventually (eventually_ge_atTop (4 * (1 - ‖τ α‖)⁻¹)),
    y.eventually (eventually_ge_atTop (4 * (1 - exp (-(3 * κ / 4)))⁻¹)),
    z, s.limits 1 dp, squareBelow s, s.grow.eventually (eventually_ge_atTop 16)]
    with H near far price lm sq mp
  intro P u hu ct G β ev I inst t e coeff f
  have r : P.R ≤ cost S (s.m H) (Fintype.card J) :=
    P.count.trans (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (le_max_right _ _))
  have hn := (limitBounds lm).1
  have mn : 16 * (s.m H : ℝ) ≤ limit H (s.m H) δ := by
    refine le_trans (mul_le_mul_of_nonneg_right mp (Nat.cast_nonneg _)) ?_
    rw [← pow_two]
    exact_mod_cast sq.trans hn
  exact main f hs ct l ev ap cp v ep kp eq rfl rfl one bk.le ck near far rfl
    (lm.hh.trans_le hn) mn (price _ r u hu)

end Auxiliary
end CandidateI.SparsePlace
