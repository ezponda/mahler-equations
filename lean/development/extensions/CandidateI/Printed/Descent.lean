import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoScalarPoint

/-!
# Lemmas 11.2, 12.1 and 13.1: the coefficient window and the lowering of a relation

Article I, Sections 11 to 13 (`filters.tex`; `window.tex`;
`product.tex`). The development states these lemmas for every multiplier
`0 < u ≤ 2 Q^ρ`, or without recording the lower bound for the multiplier it finds. Here the centre is
an allowed `x = u Q`, with `u = 1` or `U ≤ u ≤ 2U`, `U = Q^ρ`, as in the paper.

Dictionary with `ArticleOne.I4Descenso*`:
* `Parameters` contains (parameters): `0 < ρ < 1/(100(|S|+1)(D+1))`, `δ = κ = ρ/(100(|S|+1)(D+1))`,
  the mesh `m = κ/(4|S|)`, the width exponent `η = κ/(8|S|)`; `widthAt η Q = ⌊Q^η⌋ = w`;
* `Mesh` is the list of boxes with the assignment of the interior indices; `M.filterSide cat true` is
  `𝒥₊`, the product of the filters of the boxes with `𝔟 ≥ Q^{1/2}`, and `M.filterSide cat false` is
  `𝒥₋` (`filter_sign`);
* `M.plus L i` is `F_{i,+}`: a summand of type `ι` is positive when `s ≥ Q^{1/2}`, a regular summand
  has the sign of the box assigned to `f s`, and is positive when `f s` is exterior (`plus_sign`);
* `Tx x 𝒥₊ F₊ P` is `T_x P = [z^x] 𝒥₊(z) P(F₊(z) + Y)`;
* `L.f i` is the conductor of the column `i`, and `0` for the type `ι`; `ActiveRow T P d z Q` says that
  the type of `z` has the largest conductor among the active types of `P`, `deg P = d + 1`, and that
  `∑_{i ∈ I} c_i(Q) ∂_i P_{d+1} ≠ 0`, `I` the indices of the type of `z`.

The proofs are those of the development, with the lower bound for `u` kept.
-/

set_option autoImplicit false

open I4Descenso ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial NumberField
open scoped Classical

noncomputable section
namespace CandidateI.Printed.Descent

/-- The allowed multipliers: `u = 1` or `U ≤ u ≤ 2U`, `U = Q^ρ`. -/
def Allowed (ρ : ℝ) (Q u : ℕ) : Prop := u = 1 ∨ (Q:ℝ)^ρ ≤ u ∧ (u:ℝ) ≤ 2*(Q:ℝ)^ρ

theorem Allowed.bounds {ρ : ℝ} {Q u : ℕ} (h : Allowed ρ Q u) (hρ : 0 ≤ ρ) (hQ : 0 < Q) :
    0 < u ∧ (u:ℝ) ≤ 2*(Q:ℝ)^ρ := by
  have one : 1 ≤ (Q:ℝ)^ρ := one_le_rpow (by exact_mod_cast hQ) hρ
  rcases h with rfl | ⟨low,high⟩
  · exact ⟨one_pos,by rw [Nat.cast_one]; linarith⟩
  · exact ⟨by exact_mod_cast (zero_lt_one.trans_le (one.trans low)),high⟩

section Window

variable {S : Alphabet} {I : Type} {J Q D budget R : ℕ} {ρ δ m η : ℝ}

/-- The sign of a box: `+` when `𝔟 ≥ Q^{1/2}`. -/
theorem filter_sign (M : Mesh S J Q δ ρ m) (cat : Catalogue S budget R) (b : Bool) :
    M.filterSide cat b =
      ∏ j ∈ M.A.filter (fun j => decide (Q ≤ M.H j ^ 2) = b), W (cat.P (M.H j)) (M.H j) := rfl

/-- The sign of a summand: type `ι` by `s ≥ Q^{1/2}`; a regular summand by the box assigned to `f s`,
and `+` when `f s` is exterior. -/
theorem plus_sign (M : Mesh S J Q δ ρ m) (L : Columns S I) (i : I) (n : ℕ) :
    PowerSeries.coeff n (M.plus L i) = ∑ s ∈ (Plan.allowed S n).filter (fun s =>
      if L.f i = 0 then Q ≤ s ^ 2 else
        match M.owner (L.f i * s) with
        | none => True
        | some j => Q ≤ M.H j ^ 2), PowerSeries.coeff n (inputSeed L i s) := by
  rw [Mesh.plus, PowerSeries.coeff_mk]
  exact Finset.sum_congr (Finset.filter_congr fun _ _ => Iff.rfl) fun _ _ => rfl

variable [Fintype I] [Nonempty I]

/-- **Lemma 11.2 (`signedlemma`).** For large `Q` supported on `S`, every polynomial `P` of degree at
most `D` and every allowed `x = u Q`: `[z^{x-h}] 𝒥(z) P(F(z)) = 0` for `1 ≤ h ≤ w`, and
`[z^{x+h}] 𝒥(z) P(F(z)) = 𝒥₋(0) [z^h] (T_x P)(F(z))` for `0 ≤ h ≤ w`. Also `[z^Q] 𝒥₊ = 0`.
Uses: input (a), through Lemma 3.3. -/
theorem signed_lemma [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η) (dp : 0 < D)
    (L : Columns S I) :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)),
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∃ M : Mesh S J Q δ ρ m, PowerSeries.coeff Q (M.filterSide cat true) = 0 ∧
        ∀ u : ℕ, Allowed ρ Q u → ∀ P : MP I, P.totalDegree ≤ D →
          (∀ h : ℕ, 1 ≤ h → h ≤ widthAt η Q → h ≤ u*Q →
            PowerSeries.coeff (u*Q-h) ((M.filterSide cat true*M.filterSide cat false)*
              MvPolynomial.aeval (Mesh.input L) P) = 0) ∧
          ∀ h : ℕ, h ≤ widthAt η Q →
            PowerSeries.coeff (u*Q+h) ((M.filterSide cat true*M.filterSide cat false)*
                MvPolynomial.aeval (Mesh.input L) P) =
              PowerSeries.coeff 0 (M.filterSide cat false) * PowerSeries.coeff h
                (MvPolynomial.aeval (Mesh.input L) (Tx (u*Q) (M.filterSide cat true) (M.plus L) P)) := by
  obtain ⟨J,cat,win⟩ := printedWindow hs h dp L
  refine ⟨J,cat,?_⟩
  filter_upwards [win,eventually_gt_atTop (0:ℕ)] with Q window qp
  intro sm
  obtain ⟨M,zero,copies⟩ := window sm
  refine ⟨M,zero,fun u al P deg => ?_⟩
  obtain ⟨up,high⟩ := al.bounds h.positive.le qp
  have c := copies u up high P deg
  refine ⟨fun h h1 hw hx => c.gap _ (Nat.sub_le_sub_left hw _) (by omega),fun h hw => ?_⟩
  have e := c.copy h hw
  rw [PowerSeries.coeff_C_mul] at e
  exact e

end Window

section Detection

variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D : ℕ} {ρ δ m η : ℝ}
  {N K₀ F : ℕ} [NeZero N] {L : Columns S I}

/-- Lemma 12.1 with one mesh for all polynomials: for large `Q` supported on `S` there is a mesh whose
window holds at every allowed `x = u Q` for every `P` of degree at most `D`, and for every `P` with an
active row some allowed `x` gives `T_x P ≠ 0` and `deg T_x P = deg P - 1`.
Uses: input (a), through Lemma 3.3. -/
theorem detect_uniform [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (T : Typed L N K₀ F) :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)) (q₀ : ℕ),
      ∀ (Q : ℕ), q₀ ≤ Q → Q.primeFactors ⊆ S →
      ∃ M : Mesh S J Q δ ρ m,
        (∀ P : MP I, P.totalDegree ≤ D → ∀ u : ℕ, Allowed ρ Q u →
          Copies (u*Q) (widthAt η Q)
            ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input L) P)
            (PowerSeries.C (PowerSeries.coeff 0 (M.filterSide cat false)) *
              MvPolynomial.aeval (input L) (Tx (u*Q) (M.filterSide cat true) (M.plus L) P))) ∧
        ∀ (P : MP I) (d : ℕ), P.totalDegree = d+1 → P.totalDegree ≤ D →
          ∀ z : I, ActiveRow T P d z Q →
          ∃ u : ℕ, Allowed ρ Q u ∧
            Tx (u*Q) (M.filterSide cat true) (M.plus L) P ≠ 0 ∧
            (Tx (u*Q) (M.filterSide cat true) (M.plus L) P).totalDegree = d := by
  obtain ⟨J,cat,win⟩ := printedWindow hs h dp L
  obtain ⟨q₀,threshold⟩ := eventually_atTop.1
    (win.and ((detectE hs h cat L).and ((nodes (I := I) hs h cat N K₀ F).and
      ((columnTrace hs h cat L N K₀ F).and ((ceiling hs h cat).and (eventually_gt_atTop (0:ℕ)))))))
  refine ⟨J,cat,q₀,?_⟩
  intro Q lo sm
  obtain ⟨window,E,grid,trace,small,qp⟩ := threshold Q lo
  obtain ⟨M,_,copies⟩ := window sm
  obtain ⟨G⟩ := grid M
  refine ⟨M,fun P le u al => ?_,?_⟩
  · obtain ⟨up,high⟩ := al.bounds h.positive.le qp
    exact copies u up high P le
  intro P d deg le z row
  obtain ⟨max,active⟩ := row
  by_cases hz : L.f z = 0
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [one_mul]
    apply E sm M P d deg
    · intro r hr
      by_contra nz
      exact hr (Nat.eq_zero_of_le_zero ((max r nz).trans hz.le))
    · rw [sum_filter]
      simpa only [I4Descenso.gradient,Typed.weights,dite_eq_left hz,ite_smul,zero_smul] using active
  let Z := T.row z hz
  let w := PowerSeries.coeff 0 (M.filterSide cat true)
  let c := fun r => w*T.weights z Q r
  have act : I4Descenso.gradient c (homogeneousComponent (d+1) P) ≠ 0 := by
    have nz : w ≠ 0 := filterNonzero M cat qp true
    simpa only [c,I4Descenso.gradient,Finset.smul_sum,mul_smul] using smul_ne_zero nz active
  have formula (r) (pr : pderiv r (homogeneousComponent (d+1) P) ≠ 0) :
      SampleSum G Z.seed Z.k (G.read L r) (c r) := by
    by_cases hr : L.f r = 0
    · have zero : G.read L r = 0 := by
        funext a j
        simp only [Nodes.read,G.kill a j L r hr,Rat.cast_zero,Pi.zero_apply]
      simp only [zero,c,Typed.weights,dite_eq_right hz,dite_eq_left hr,mul_zero,Rat.cast_zero]
      exact .zero
    let R := T.row r hr
    have lt : R.g ≤ Z.g := R.eq.ge.trans ((max r pr).trans Z.eq.le)
    have cap : L.order r+1 ≤ L.poles D :=
      (le_sup (f := fun t => L.order t+1) (mem_univ r)).trans (Nat.le_mul_of_pos_left _ dp)
    simp only [c,Typed.weights,dite_eq_right hz,dite_eq_right hr]
    exact trace sm M G Z.g Z.seed Z.k r R lt cap
  obtain ⟨a,j,nonzero⟩ := readGradient G Z.dvd Z.seed Z.k L _ c formula act
  obtain ⟨low,high⟩ := G.bounds a j
  have zero : PowerSeries.coeff (G.u a j*Q) (M.filterSide cat true) = 0 := by
    by_contra nz
    have lt := small M _ nz
    rw [Nat.cast_mul] at lt
    exact lt.not_ge (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _))
  exact ⟨G.u a j,Or.inr ⟨low,high⟩,detect P _ d _ _ deg zero nonzero⟩

/-- **Lemma 12.1 (`detectrow`).** Let `P ∈ ℚ[Y]` have degree `d + 1`, `1 ≤ d + 1 ≤ D`. Take an active
type of largest conductor, the type `ι` being chosen only if no regular type is active. If `Q` is
sufficiently large and `∑_{i ∈ I} c_i(Q) ∂_i P_{d+1} ≠ 0`, then some allowed `x = u Q` gives
`deg T_x P = d`. The threshold `q₀` for `Q` is uniform in `P`. The window of Lemma 11.2 holds at the same
`x`.
Uses: input (a), through Lemma 3.3. -/
theorem detect_row [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (T : Typed L N K₀ F) :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)) (q₀ : ℕ),
      ∀ (Q : ℕ), q₀ ≤ Q → Q.primeFactors ⊆ S →
      ∀ (P : MP I) (d : ℕ), P.totalDegree = d+1 → P.totalDegree ≤ D →
      ∀ z : I, ActiveRow T P d z Q →
      ∃ (M : Mesh S J Q δ ρ m) (u : ℕ), Allowed ρ Q u ∧
        let x := u*Q
        let R := Tx x (M.filterSide cat true) (M.plus L) P
        Copies x (widthAt η Q)
          ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input L) P)
          (PowerSeries.C (PowerSeries.coeff 0 (M.filterSide cat false)) *
            MvPolynomial.aeval (input L) R) ∧ R ≠ 0 ∧ R.totalDegree = d := by
  obtain ⟨J,cat,q₀,all⟩ := detect_uniform hs h dp T
  refine ⟨J,cat,q₀,fun Q lo sm P d deg le z row => ?_⟩
  obtain ⟨M,window,drop⟩ := all Q lo sm
  obtain ⟨u,al,nz,low⟩ := drop P d deg le z row
  exact ⟨M,u,al,window P le u al,nz,low⟩

end Detection

variable {K : Type*} [Field K] [NumberField K] {α : K}
  {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D p : ℕ} {ρ δ m η : ℝ}

/-- `T_x P`, `x = u Q`, is nonzero of degree `deg P - 1`. -/
def Drops {J Q budget R : ℕ} (cat : Catalogue S budget R) (M : Mesh S J Q δ ρ m) (A : Data S I)
    (P : MvPolynomial I ℤ) (u : ℕ) : Prop :=
  Tx (u*Q) (M.filterSide cat true) (M.plus A.columns) (ratPoly P) ≠ 0 ∧
    (Tx (u*Q) (M.filterSide cat true) (M.plus A.columns) (ratPoly P)).totalDegree + 1 = P.totalDegree

/-- The clearing of denominators in `T_x P`, with the height of the result, at every allowed `x`
that lowers the degree by one. Uses: input (a). -/
theorem clear_step [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p) :
    ∃ (J : ℕ) (cat : Catalogue S (A.columns.poles D) (boxes S J)) (C : ℕ),
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∃ M : Mesh S J Q δ ρ m,
      ∀ P : MvPolynomial I ℤ, 0 < P.totalDegree → P.totalDegree ≤ D →
      (∀ z : I, ActiveRow A.typed (ratPoly P) (P.totalDegree-1) z Q →
        ∃ u : ℕ, Allowed ρ Q u ∧ Drops cat M A P u) ∧
      ∀ u : ℕ, Allowed ρ Q u → Drops cat M A P u →
        let x := u*Q
        let R := Tx x (M.filterSide cat true) (M.plus A.columns) (ratPoly P)
        Cleared P Q C x (widthAt η Q) R
          ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input A.columns) (ratPoly P))
          (PowerSeries.C (coeff 0 (M.filterSide cat false)) * MvPolynomial.aeval (input A.columns) R) := by
  obtain ⟨J,cat,q₀,detect⟩ := detect_uniform hs h dp A.typed
  obtain ⟨K,cost⟩ := uniformCost (ρ := ρ) (δ := δ) (m := m) cat A growth D
  let C := 3*K
  refine ⟨J,cat,C,?_⟩
  filter_upwards [eventually_ge_atTop q₀, fitSquare h, eventually_ge_atTop (2:ℕ)] with Q big sq large
  intro sm
  have qp : 0 < Q := by omega
  obtain ⟨M,window,lower⟩ := detect Q big sm
  refine ⟨M,fun P pos le => ⟨fun z row => ?_,fun u al low => ?_⟩⟩
  · have deg : P.totalDegree = P.totalDegree-1+1 := by omega
    obtain ⟨u,al,nz,drop⟩ :=
      lower (ratPoly P) _ ((ratDegree P).trans deg) ((ratDegree P).le.trans le) z row
    exact ⟨u,al,nz,(congrArg (·+1) drop).trans deg.symm⟩
  obtain ⟨nz,rd⟩ := low
  have win := window (ratPoly P) ((ratDegree P).le.trans le) u al
  obtain ⟨up,high⟩ := al.bounds h.positive.le qp
  have room := sq u up high
  let R := Tx (u*Q) (M.filterSide cat true) (M.plus A.columns) (ratPoly P)
  change R.totalDegree+1 = P.totalDegree at rd
  obtain ⟨d,dp,bd,control⟩ := cost (Q^2)
  have main := control Q qp M _ _ _ (ratCost P) ((ratDegree P).le.trans le)
  rw [one_mul] at main
  have cap : (Q^2+2)^K ≤ Q^C := by
    unfold C
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_right (Q^2) large]) _
  have tx : PolyCost d (sizeZ P*Q^C) R := fun a =>
    (main.1 _ ((Nat.le_add_right _ _).trans room.2) a).weaken (Nat.mul_le_mul_left _ cap)
  obtain ⟨R',eq,sz,degr,nonzero⟩ := clearPoly tx dp
  refine ⟨win,room,nz,rd,
    ⟨d,dp,bd.trans cap,main.2.1.weaken (Nat.mul_le_mul_left _ cap),R',eq,nonzero nz,
      (congrArg (·+1) degr).trans rd,heightBound P R' large sz⟩,?_⟩
  intro n
  obtain ⟨b,bp,bound,localCost⟩ := cost n
  have nb : (n+2)^K ≤ (n+2)^C := Nat.pow_le_pow_right (by omega) (by unfold C; omega)
  have z := (localCost Q qp M _ _ _ (ratCost P) ((ratDegree P).le.trans le)).2.1
  rw [one_mul] at z
  exact ⟨b,bp,bound.trans nb,z.weaken (Nat.mul_le_mul_left _ nb),d*b,Nat.mul_pos dp bp,
    Nat.mul_le_mul (bd.trans cap) (bound.trans nb),
    (localCost Q qp M R _ _ tx (by omega)).2.2.weaken (Nat.mul_le_mul_left _ nb)⟩

/-- **Lemma 13.1 (`onestep`), at every allowed centre.** Constants `C`, `ε₁ > 0` and `Q₀` depend on
the list and on `D` only. For `Q ≥ Q₀` supported on `S` there is a mesh, the same for all `P`, such that
for every `P ∈ ℤ[Y]`, `1 ≤ deg P ≤ D`: if (activerow) holds, some allowed `x = u Q` gives `T_x P ≠ 0` of
degree `deg P - 1` (Lemma 12.1); and at every allowed `x` with this property a positive integral multiple
`P' = d T_x P` has integer coefficients, `deg P' = deg P - 1` and `H(P') ≤ H(P) + C log Q`, and for
`H(P) ≤ ε₁ w` the bounds `|P(y_v)|_v ≤ |α|_v^{2x}` at all contracting places `v` imply
`|P'(y_v)|_v ≤ |α|_v^{w/2}` at all of them.
Uses: input (a), through Lemma 3.3. -/
theorem every_step [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ (J : ℕ) (cat : Catalogue S (A.columns.poles D) (boxes S J)) (C : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∃ M : Mesh S J Q δ ρ m,
      ∀ P : MvPolynomial I ℤ, 0 < P.totalDegree → P.totalDegree ≤ D →
      (∀ z : I, ActiveRow A.typed (ratPoly P) (P.totalDegree-1) z Q →
        ∃ u : ℕ, Allowed ρ Q u ∧ Drops cat M A P u) ∧
      ∀ u : ℕ, Allowed ρ Q u → Drops cat M A P u →
        let x := u*Q
        let w := widthAt η Q
        let Y := input A.columns
        let R := Tx x (M.filterSide cat true) (M.plus A.columns) (ratPoly P)
        let Z := (M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval Y (ratPoly P)
        let B := PowerSeries.C (coeff 0 (M.filterSide cat false))*MvPolynomial.aeval Y R
        Copies x w Z B ∧ 2*w ≤ x ∧ x+w ≤ Q^2 ∧
        ∃ d : ℕ, 0 < d ∧ d ≤ Q^C ∧ Through (Q^2) d (sizeZ P*Q^C) Z ∧
          ∃ P' : MvPolynomial I ℤ, ratPoly P' = (d:ℚ) • R ∧ P' ≠ 0 ∧
            P'.totalDegree+1 = P.totalDegree ∧ heightZ P' ≤ heightZ P + C*log Q ∧
            (heightZ P ≤ ε*w →
              (∀ v : Place K, mag v α < 1 → observed Y P α v ≤ mag v α^(2*x)) →
              ∀ v : Place K, mag v α < 1 → observed Y P' α v ≤ mag v α^((w:ℝ)/2)) := by
  obtain ⟨J,cat,C,step⟩ := clear_step hs h dp A growth
  obtain ⟨ε,pos,move⟩ := propagate ne ex (placePower K C)
  let b := filterScale K cat
  obtain ⟨T₀,tp,cap⟩ := tailCeiling ne (placePower K (filterPower cat))
  obtain ⟨q₀,ready⟩ := eventually_atTop.1 ((logLoss h.bounds.1 pos (overhead K C)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop b).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((b*T₀)^2))))
  refine ⟨J,cat,C,ε,pos,?_⟩
  filter_upwards [step,eventually_ge_atTop q₀] with Q pick big
  intro sm
  obtain ⟨M,every⟩ := pick sm
  refine ⟨M,fun P Ppos deg => ⟨(every P Ppos deg).1,fun u al low => ?_⟩⟩
  have cleared := (every P Ppos deg).2 u al low
  obtain ⟨⟨large,lq,wp,loss⟩,bq,scale⟩ := ready Q big
  have qp : 0 < Q := by omega
  obtain ⟨d,dpos,bd,clear,P',eq,nz,drop,height⟩ := cleared.clear
  refine ⟨cleared.copy,cleared.fit.1,cleared.fit.2,
    d,dpos,bd,clear,P',eq,nz,drop,height,?_⟩
  intro small initial
  have packet := cleared.packet K large lq wp dpos bd clear
  apply move _ _ _ _ _ _ _ _ packet cleared.fit.1 small loss
  · intro v lt
    have comp := (comparePlace v ne lt cat M qp A growth P P' _ dpos eq).2
    have bound := (absorbFilter K C Q d large bd (show 0 ≤ b by unfold b filterScale; positivity)
      bq tp (le_refl T₀) scale).2
    apply comp.trans
    apply mul_le_mul_of_nonneg_right bound
    cases v <;> exact norm_nonneg _
  · intro v lt
    have comp := (comparePlace v ne lt cat M qp A growth P P' _ dpos eq).1
    have gp : 0 ≤ tailFactor (mag v α) (placePower K (filterPower cat)) := by
      have := mag_pos v ne
      exact tsum_nonneg fun _ => by positivity
    have bound := (absorbFilter K C Q d large bd (show 0 ≤ b by unfold b filterScale; positivity)
      bq gp (cap v lt) scale).1
    exact comp.trans (mul_le_mul bound (initial v lt) (by cases v <;> exact norm_nonneg _) (exp_pos _).le)

/-- **Lemma 13.1 (`onestep`).** Let `P ∈ ℤ[Y]`, `1 ≤ deg P ≤ D`, let `Q ≥ Q₀` satisfy (activerow) and
let `x = u Q` be the allowed centre of Lemma 12.1. A positive integral multiple `P' = d T_x P` has integer
coefficients, `deg P' = deg P - 1` and `H(P') ≤ H(P) + C log Q`. There is `ε₁ > 0`, independent of `P`
as is `Q₀`, such that for `H(P) ≤ ε₁ w` the bounds `|P(y_v)|_v ≤ |α|_v^{2x}` at all contracting places
`v` imply `|P'(y_v)|_v ≤ |α|_v^{w/2}` at all of them. Here `mag v α = |α|_v` and
`observed Y P α v = |P(y_v)|_v`.
Uses: input (a), through Lemma 3.3. -/
theorem one_step [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ (J : ℕ) (cat : Catalogue S (A.columns.poles D) (boxes S J)) (C : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∀ (P : MvPolynomial I ℤ), 0 < P.totalDegree → P.totalDegree ≤ D →
      ∀ z : I, ActiveRow A.typed (ratPoly P) (P.totalDegree-1) z Q →
      ∃ (M : Mesh S J Q δ ρ m) (u : ℕ),
        Allowed ρ Q u ∧
        let x := u*Q
        let w := widthAt η Q
        let Y := input A.columns
        let R := Tx x (M.filterSide cat true) (M.plus A.columns) (ratPoly P)
        let Z := (M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval Y (ratPoly P)
        let B := PowerSeries.C (coeff 0 (M.filterSide cat false))*MvPolynomial.aeval Y R
        Copies x w Z B ∧ 2*w ≤ x ∧ x+w ≤ Q^2 ∧
        ∃ d : ℕ, 0 < d ∧ d ≤ Q^C ∧ Through (Q^2) d (sizeZ P*Q^C) Z ∧
          ∃ P' : MvPolynomial I ℤ, ratPoly P' = (d:ℚ) • R ∧ P' ≠ 0 ∧
            P'.totalDegree+1 = P.totalDegree ∧ heightZ P' ≤ heightZ P + C*log Q ∧
            (heightZ P ≤ ε*w →
              (∀ v : Place K, mag v α < 1 → observed Y P α v ≤ mag v α^(2*x)) →
              ∀ v : Place K, mag v α < 1 → observed Y P' α v ≤ mag v α^((w:ℝ)/2)) := by
  obtain ⟨J,cat,C,ε,pos,step⟩ := every_step hs h dp A growth ne ex
  refine ⟨J,cat,C,ε,pos,step.mono fun Q all sm P Ppos deg z row => ?_⟩
  obtain ⟨M,every⟩ := all sm
  obtain ⟨u,al,low⟩ := (every P Ppos deg).1 z row
  exact ⟨M,u,al,(every P Ppos deg).2 u al low⟩

end CandidateI.Printed.Descent
