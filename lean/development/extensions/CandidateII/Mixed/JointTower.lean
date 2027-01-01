import CandidateII.Mixed.JointContact
import CandidateII.Mixed.ConstControl

/-!
# The joint tower and its certificate (Lemma `mixed:transport`)

The joint tower is the disjoint union of the tower of the constant equations and of the tower of the
variable blocks. `joint_certified` verifies for it all hypotheses of Proposition `core:criterion` at a
place: polynomial size, convergence, the contact estimate, the coefficient bounds, the values, and the
clearing of denominators of Lemma `core:height` (`II109.height`, applied to the joint format).
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II106 II107 II108 Filter
open II154 (Tags)
open scoped Classical NumberField

theorem contact_restrict {E U V : Type} [Field E] {lb : U → ℕ} {Z : U → PowerSeries E}
    (h : UniformContact lb Z) (f : V ↪ U) : UniformContact (lb ∘ f) (Z ∘ f) := by
  obtain ⟨B, h⟩ := h
  exact ⟨B, fun m D L i => h m D L (i.trans f)⟩

/-- Lemma `core:height` and the bound of its cost, for a polynomial of any degree. -/
theorem clear_exists {K A : Type} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] (T : Tower K A) (β : K)
    (fmt : format T β) (P : MvPolynomial (Fin (T.size 0)) K) (hn : P ≠ 0)
    (E₀ : IntermediateField ℚ K) (n₀ : NumberField E₀) :
    ∃ E : IntermediateField ℚ K, ∃ _ : NumberField E, E₀ ≤ E ∧ ∃ a : ℝ, 0 < a ∧
      ∀ᶠ k in atTop, ∃ d : K, d ≠ 0 ∧
        ∀ m, ∃ x : 𝓞 E, E.val.toRingHom (x : E) = d * (T.push P k).coeff m ∧
          ∀ τ : E →+* ℂ, ‖τ (x : E)‖ ≤ Real.exp (Real.exp (a * k)) := by
  by_cases hd : P.totalDegree = 0
  · exact ⟨E₀, n₀, le_rfl, 1, one_pos,
      Eventually.of_forall (constantCost T E₀.val.toRingHom P hn hd)⟩
  · obtain ⟨E, nE, le, D, L, r, hD, hL, cl⟩ :=
      II109.height A T β fmt P hn (Nat.pos_of_ne_zero hd) E₀ n₀
    obtain ⟨a, ha, hk⟩ := costBound D L P.totalDegree r hD hL
    refine ⟨E, nE, le, a, ha, ?_⟩
    filter_upwards [cl, eventually_ge_atTop 1] with k ck gk
    obtain ⟨d, hne, hx⟩ := ck
    refine ⟨d, hne, fun m => ?_⟩
    obtain ⟨x, xe, xh⟩ := hx m
    exact ⟨x, xe, fun τ => (xh τ).trans (Real.exp_le_exp.mpr (hk k gk))⟩

/-- Absolute convergence in the open unit disk of `Ω` of the series whose coefficients satisfy the
bounds of condition (ii) of Proposition `core:criterion`. -/
def PlaceConverges (Ω : Type) [NormedField Ω] : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* Ω) (f : PowerSeries E) (b c : ℕ), 1 ≤ b →
    controlled b c f → ∀ z : Ω, ‖z‖ < 1 →
      Summable fun n : ℕ => ‖σ (PowerSeries.coeff n f) * z ^ n‖

theorem converges_complex : PlaceConverges ℂ :=
  fun _ _ _ σ _ _ _ _ hf z hz => (hf.sums z hz σ).norm

theorem converges_finite {Ω : Type} [NormedField Ω] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Ω]
    [IsUltrametricDist Ω] : PlaceConverges Ω :=
  fun _ _ _ σ f b c hb hf z hz => II180.converges (p := p) σ z hz f b hb ((c : ℝ) + 1) (by positivity)
    fun n => (hf n n le_rfl).2

variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [hl : Fact l.Prime]
  {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)} {α : K} {H : ℕ} {r : ℕ}
  (Es : Fin r → ConstEq l q) (s : Finset (ChainIndex q r ⊕ Good t N α H))
  (F : ∀ b : Block N, G b.1 → Germ K) (act : active t N) (hq : 2 ≤ q) (hql : Nat.Coprime q l)

/-- The joint tower. -/
def jointTower : Tower K (ChainIndex q r ⊕ Good t N α H) :=
  towerSum (constTower Es hql α H s.toLeft) (tower s.toRight act hq hql)

/-- The coordinates that occur in the joint tower. -/
abbrev JointUsed := ChainIndex q r ⊕ Used s.toRight

/-- Their labels. -/
def jointLabel : JointUsed s → ℕ := Sum.elim (fun x => x.val.2) (label s.toRight)

/-- Their series over `K`. -/
def jointUsedSeries : JointUsed s → PowerSeries K :=
  Sum.elim (cSer K Es) (fun u => series F u.val.val)

/-- The enumeration of the `k`-th level. -/
def jointListed (k : ℕ) : Fin ((jointTower Es s act hq hql).size k) ↪ JointUsed s :=
  sumIdx (enum (rowLevels (chainRows Es α H) s.toLeft k)) (listed s.toRight k)

theorem jointListed_left (k : ℕ) (i : Fin (rowLevels (chainRows Es α H) s.toLeft k).card) :
    jointListed Es s act hq hql k (Fin.castAdd (levels s.toRight k).card i) =
      Sum.inl (enum (rowLevels (chainRows Es α H) s.toLeft k) i) := sumIdx_left _ _ i

theorem jointListed_right (k : ℕ) (i : Fin (levels s.toRight k).card) :
    jointListed Es s act hq hql k
        (Fin.natAdd (rowLevels (chainRows Es α H) s.toLeft k).card i) =
      Sum.inr (listed s.toRight k i) := sumIdx_right _ _ i

include act in
/-- The contact estimate for the coordinates of the joint tower. -/
theorem joint_zone (ct : ∀ (T : Tags N G) (J : ℕ),
      UniformContact (jointLab (q := q) N T J r) (jointFam T J F Es)) :
    UniformContact (jointLabel s) (jointUsedSeries Es s F) := by
  let S := s.toRight
  let T := S.image (fun z => tag z.val)
  let J := S.sup (fun z => (jet z.val).order)
  have incl : ∀ u : Used S, tag u.val.val ∈ T ∧ (jet u.val.val).order ≤ J := by
    intro u
    obtain ⟨z, hz, he, hj, hr, hw⟩ := (liftUsed S act u).property
    exact ⟨Finset.mem_image.mpr ⟨z, hz, he.symm⟩, (Nat.add_le_add (Nat.add_le_add hj hr) hw).trans
      (Finset.le_sup (f := fun z : Good t N α H => (jet z.val).order) hz)⟩
  let f : JointUsed s ↪ Window N G q T J ⊕ ChainIndex q r :=
    ⟨Sum.elim Sum.inr (fun u => Sum.inl ⟨u.val.val, incl u⟩), by
      rintro (x | u) (y | v) h
      · exact congrArg Sum.inl (Sum.inr.inj h)
      · exact absurd h Sum.inr_ne_inl
      · exact absurd h Sum.inl_ne_inr
      · have h1 := congrArg (fun w : Window N G q T J => w.val) (Sum.inl.inj h)
        exact congrArg Sum.inr (Subtype.ext (Subtype.ext h1))⟩
  have h := contact_restrict (ct T J) f
  have e1 : jointLab (q := q) N T J r ∘ f = jointLabel s := by
    funext x
    rcases x with x | x <;> rfl
  have e2 : jointFam T J F Es ∘ f = jointUsedSeries Es s F := by
    funext x
    rcases x with x | x <;> rfl
  rw [e1, e2] at h
  exact h

/-- Condition (i) of Proposition `core:criterion` for the joint tower. -/
theorem joint_contactInput {E : Type} [Field E] (Z : JointUsed s → PowerSeries E)
    (h : UniformContact (jointLabel s) Z) :
    ContactInput (jointTower Es s act hq hql).size (fun k => Z ∘ jointListed Es s act hq hql k) := by
  obtain ⟨p, hp⟩ := sizePoly s.toRight act hq hql
  let B := constBase s.toLeft + base s.toRight
  let g := constGrow Es + grow s.toRight
  have hB : 0 < B := Nat.add_pos_left (Nat.succ_pos _) _
  have hg : 0 < g := Nat.add_pos_left (Nat.succ_pos _) _
  refine convertContact (jointLabel s) Z h _ (jointListed Es s act hq hql) (fun k => B * g ^ k) ?_ ?_
    (Polynomial.C ((r * s.toLeft.card : ℕ) : ℝ) * (Polynomial.X + 1) ^ (chainLetters Es).card + p)
    (Polynomial.C (Real.log B) + Polynomial.X * Polynomial.C (Real.log g)) ?_ ?_
  · intro k
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · intro k i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine (congrArg (jointLabel s) (jointListed_left Es s act hq hql k i)).le.trans ?_
      obtain ⟨_, _, _, hb⟩ := const_reach Es hql α H s.toLeft k _
        (enum_mem (rowLevels (chainRows Es α H) s.toLeft k) i)
      exact hb.trans (Nat.mul_le_mul (Nat.le_add_right _ _)
        (Nat.pow_le_pow_left (Nat.le_add_right _ _) _))
    · refine (congrArg (jointLabel s) (jointListed_right Es s act hq hql k i)).le.trans ?_
      obtain ⟨_, _, _, _, _, _, _, hb⟩ := reach s.toRight act k (idx s.toRight k i) (enum_mem _ _)
      exact hb.trans (Nat.mul_le_mul (Nat.le_add_left _ _)
        (Nat.pow_le_pow_left (Nat.le_add_left _ _) _))
  · intro k
    change (((rowLevels (chainRows Es α H) s.toLeft k).card + (levels s.toRight k).card : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Polynomial.eval_add]
    refine add_le_add ?_ (hp k)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    exact_mod_cast const_card Es hql α H s.toLeft k
  · intro k
    have hB' : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
    have hg' : (g : ℝ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hg.ne')
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Nat.cast_mul, Nat.cast_pow, Real.log_mul hB' hg', Real.log_pow]
    exact le_rfl

theorem joint_size : ∃ p : Polynomial ℝ, ∀ k : ℕ,
    ((jointTower Es s act hq hql).size k : ℝ) ≤ p.eval (k : ℝ) := by
  obtain ⟨p, hp⟩ := sizePoly s.toRight act hq hql
  refine ⟨Polynomial.C ((r * s.toLeft.card : ℕ) : ℝ) *
    (Polynomial.X + 1) ^ (chainLetters Es).card + p, fun k => ?_⟩
  change (((rowLevels (chainRows Es α H) s.toLeft k).card + (levels s.toRight k).card : ℕ) : ℝ) ≤ _
  rw [Nat.cast_add, Polynomial.eval_add]
  refine add_le_add ?_ (hp k)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact_mod_cast const_card Es hql α H s.toLeft k

variable {Ω : Type} [NormedField Ω] [CompleteSpace Ω] [Algebra K Ω]

/-- The values of the joint family at level `k`. -/
def jointValue (t : Data l q I G) (N : I → Set (K × K)) (α : K) (H : ℕ) (Ω : Type) [NormedField Ω]
    [Algebra K Ω] (Es : Fin r → ConstEq l q) (F : ∀ b : Block N, G b.1 → Germ K) (k : ℕ) :
    ChainIndex q r ⊕ Good t N α H → Ω :=
  Sum.elim (chainValue Ω q (chainSymbols Es) α k) (fun u => II181.valAt (q := q) N Ω α F k u.val)

/-- One step of the tower of the variable blocks at any place (`II181.rowIdentity`). -/
theorem variable_step (s : Finset (Good t N α H)) (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (hz : ‖algebraMap K Ω α‖ < 1) :
    (tower s act hq hql).Step (fun k u => II181.valAt (q := q) N Ω α F k u.val) H := by
  intro k i
  let R := row t N α (H + k) (idx s k i).val
  let V := II181.valAt (q := q) N Ω α F (H + k + 1)
  let e := fun j => (idx s (k + 1) j).val
  have ei : Function.Injective e := fun _ _ he => (idx s (k + 1)).injective (Subtype.ext he)
  change II181.valAt N Ω α F (H + k) (idx s k i).val =
    algebraMap K Ω R.1 + ∑ j, algebraMap K Ω (R.2 (e j)) * II181.valAt N Ω α F (H + (k + 1)) (e j)
  rw [II181.rowIdentity t N α F sol hq hql hz]
  change rowValue R V = _
  unfold rowValue Finsupp.sum
  congr 1
  let f := fun u => algebraMap K Ω (R.2 u) * V u
  change (∑ u ∈ R.2.support, f u) = ∑ j, f (e j)
  rw [← Finset.sum_image ei.injOn]
  apply Finset.sum_subset
  · intro u hu
    obtain ⟨j, hj⟩ := cover s k i u (Finsupp.mem_support_iff.mp hu)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  · intro u _ hu
    change algebraMap K Ω (R.2 u) * _ = 0
    rw [Finsupp.notMem_support_iff.mp hu, map_zero, zero_mul]

/-- **The joint certificate**: all hypotheses of Proposition `core:criterion` for the joint tower. -/
theorem joint_certified [Algebra.IsAlgebraic ℚ K] (conv : PlaceConverges Ω)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (ct : UniformContact (jointLabel s) (jointUsedSeries Es s F))
    (P : MvPolynomial (Fin ((jointTower Es s act hq hql).size 0)) K) (hn : P ≠ 0) :
    II181.certified (jointTower Es s act hq hql) (jointValue t N α H Ω Es F) H q P := by
  have hT : ∀ j, ∀ d ∈ (chainSymbols Es j).support, d ≠ 0 :=
    fun j _ hd => (support_chainSymbols hl.out.pos hql Es j hd).1.ne'
  have fmt : format (jointTower Es s act hq hql) (α ^ q ^ H) :=
    towerSum_format _ _ _ (const_format (Ω := Ω) Es hql α H s.toLeft hq hz)
      (II181.formatTower (Ω := Ω) s.toRight act hq hql hz)
  obtain ⟨E₀, n₀, ha0, hx0, _⟩ := fieldFor s.toRight P
  obtain ⟨E, nE, le, A, hA, clear⟩ := clear_exists _ _ fmt P hn E₀ n₀
  have mem : includesNodes s.toRight E := fun z h => ⟨le (hx0 z h).1, le (hx0 z h).2⟩
  obtain ⟨Y, b, c, hb, hY⟩ := model s.toRight F hq sol (paths t hq) E mem
  obtain ⟨b', c', hb', hc'⟩ := const_controlled E hq (chainSymbols Es) hT r
  let ι : E →+* K := E.val.toRingHom
  let a : E := ⟨α, le ha0⟩
  let Z : JointUsed s → PowerSeries E := Sum.elim (cSer E Es) (fun u =>
    PowerSeries.expand (label s.toRight u) u.val.val.property.1.ne' (Y (liftUsed s.toRight act u)))
  have agree : ∀ x, PowerSeries.map ι (Z x) = jointUsedSeries Es s F x := by
    rintro (x | u)
    · change PowerSeries.map ι (PowerSeries.expand _ _ _) = PowerSeries.expand _ _ _
      rw [PowerSeries.map_expand, U_series_map ι hq _ hT]
    · exact (PowerSeries.map_expand _ _ _ _).trans (congrArg _ (hY (liftUsed s.toRight act u)).1)
  have ctE : UniformContact (jointLabel s) Z := by
    apply descend ι
    rw [show PowerSeries.map ι ∘ Z = _ from funext agree]
    exact ct
  have ctr : ∀ x, controlled (b * b') (max c c') (Z x) := by
    rintro (x | u)
    · exact (controlled.mono (hc' _ x.property.1) (dvd_mul_left _ _) (le_max_right _ _)).expandBy _ _
    · exact (controlled.mono (hY _).2 (dvd_mul_right _ _) (le_max_left _ _)).expandBy _ _
  have hbb : 1 ≤ b * b' := one_le_mul_of_one_le_of_one_le hb hb'
  let σ := (algebraMap K Ω).comp ι
  have baseEq : σ (a ^ q ^ H) = algebraMap K Ω α ^ q ^ H := by
    rw [map_pow]
    rfl
  have value : ∀ k x, II180.sumValue σ (σ (a ^ q ^ H) ^ q ^ k) (Z x) =
      Sum.elim (chainValue Ω q (chainSymbols Es) α (H + k))
        (fun u : Used s.toRight => II181.valAt (q := q) N Ω α F (H + k) u.val.val) x := by
    intro k x
    have h1 : II180.sumValue σ (σ (a ^ q ^ H) ^ q ^ k) (Z x) =
        II181.ev ((algebraMap K Ω α ^ q ^ H) ^ q ^ k) (jointUsedSeries Es s F x) := by
      rw [← agree, baseEq]
      unfold II180.sumValue II181.ev II181.term
      exact tsum_congr fun n => by rw [PowerSeries.coeff_map]; rfl
    rw [h1]
    rcases x with x | u
    · exact (cSer_value Es hq α hz H k x).2
    · exact (II181.seriesVal s.toRight F hq sol hz k u).2
  obtain ⟨pol, hp⟩ := joint_size Es s act hq hql
  refine ⟨E, inferInstance, nE, ι, a ^ q ^ H, fun k => Z ∘ jointListed Es s act hq hql k, A, hA, ?_, ?_,
    ⟨pol, Eventually.of_forall hp⟩, Eventually.of_forall ?_, joint_contactInput Es s act hq hql Z ctE,
    coefficients _ hbb (fun k i => ctr (jointListed Es s act hq hql k i)), Eventually.of_forall ?_, ?_⟩
  · rw [baseEq, norm_pow]
    exact pow_pos ha _
  · rw [baseEq, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (pow_ne_zero _ (by omega))
  · intro k i z h
    exact conv E σ _ _ _ hbb (ctr (jointListed Es s act hq hql k i)) z h
  · intro k
    funext i
    refine Eq.trans ?_ (value k (jointListed Es s act hq hql k i)).symm
    let V : JointUsed s → Ω := Sum.elim (chainValue Ω q (chainSymbols Es) α (H + k))
      (fun u : Used s.toRight => II181.valAt (q := q) N Ω α F (H + k) u.val.val)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact (congrArg (jointValue t N α H Ω Es F (H + k)) (sumIdx_left _ _ i)).trans
        (congrArg V (jointListed_left Es s act hq hql k i)).symm
    · exact (congrArg (jointValue t N α H Ω Es F (H + k)) (sumIdx_right _ _ i)).trans
        (congrArg V (jointListed_right Es s act hq hql k i)).symm
  · filter_upwards [clear] with k hk
    obtain ⟨d, hne, hx⟩ := hk
    have pn := mt (tower_degree (jointTower Es s act hq hql) P k).2.mp hn
    obtain ⟨W, wn, de, hs, eq⟩ := clean ι _ pn _ d hne hx
    exact ⟨W, wn, de, hs, d, eq⟩

/-- **Independence of the joint tower at every level**, from the contact estimate and the arithmetic
criterion at the place. -/
theorem joint_independent [Algebra.IsAlgebraic ℚ K] (conv : PlaceConverges Ω)
    (criterion : ∀ (E : Type) [Field E] [NumberField E] (a : E) (σ : E →+* Ω) u Z,
      II180.LocalCriterion q a σ u Z)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (ha : 0 < ‖algebraMap K Ω α‖) (hz : ‖algebraMap K Ω α‖ < 1)
    (act : active t N) (hq : 2 ≤ q) (hql : Nat.Coprime q l)
    (ct : ∀ (T : Tags N G) (J : ℕ), UniformContact (jointLab (q := q) N T J r) (jointFam T J F Es)) :
    AlgebraicIndependent K (jointValue t N α H Ω Es F H) := by
  refine II181.bridge (jointValue t N α H Ω Es F) H q hq criterion fun s =>
    ⟨jointTower Es s act hq hql, ?_, ?_, fun P hn =>
      joint_certified Es s F act hq hql conv sol ha hz (joint_zone Es s F act ct) P hn⟩
  · exact towerSum_step _ _ _ _ H (const_step Es hql α H s.toLeft hq hz)
      (variable_step F act hq hql s.toRight sol hz)
  · exact towerSum_initial _ _ s (rowTower_initial _ _ _) (initial s.toRight act hq hql)

end CandidateII.Mixed
