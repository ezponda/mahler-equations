import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoOneStepFull

namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial NumberField
open scoped Classical
noncomputable section

section Detection

variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D : ℕ} {ρ δ m η : ℝ}
  {N K₀ F : ℕ} [NeZero N] {L : Columns S I}

/-- The two tests of activerow at a single sufficiently large supported Q. -/
def ActiveRow (T : Typed L N K₀ F) (P : MP I) (d : ℕ) (z : I) (Q : ℕ) : Prop :=
  (∀ r, pderiv r (homogeneousComponent (d+1) P) ≠ 0 → L.f r ≤ L.f z) ∧
  gradient (T.weights z Q) (homogeneousComponent (d+1) P) ≠ 0

/-- Detectrow from one active row, with the same window and threshold as for the bands. -/
theorem detectionAtQ [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (T : Typed L N K₀ F) :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)) (q₀ : ℕ),
      ∀ (Q : ℕ), q₀ ≤ Q → Q.primeFactors ⊆ S →
      ∀ (P : MP I) (d : ℕ), P.totalDegree = d+1 → P.totalDegree ≤ D →
      ∀ z : I, ActiveRow T P d z Q →
      ∃ (M : Mesh S J Q δ ρ m) (u : ℕ), 0 < u ∧ (u:ℝ) ≤ 2*(Q:ℝ)^ρ ∧
        let x := u*Q
        let R := Tx x (M.filterSide cat true) (M.plus L) P
        Copies x (widthAt η Q)
          ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input L) P)
          (PowerSeries.C (PowerSeries.coeff 0 (M.filterSide cat false)) *
            MvPolynomial.aeval (input L) R) ∧ R ≠ 0 ∧ R.totalDegree = d := by
  obtain ⟨J,cat,win⟩ := printedWindow hs h dp L
  obtain ⟨q₀,threshold⟩ := eventually_atTop.1
    (win.and ((detectE hs h cat L).and ((nodes (I := I) hs h cat N K₀ F).and
      ((columnTrace hs h cat L N K₀ F).and ((ceiling hs h cat).and (eventually_gt_atTop (0:ℕ)))))))
  refine ⟨J,cat,q₀,?_⟩
  intro Q lo sm P d deg le z row
  obtain ⟨max,active⟩ := row
  obtain ⟨window,E,grid,trace,small,qp⟩ := threshold Q lo
  obtain ⟨M,_,copies⟩ := window sm
  obtain ⟨G⟩ := grid M
  refine ⟨M,?_⟩
  by_cases hz : L.f z = 0
  · have high : ((1:ℕ):ℝ) ≤ 2*(Q:ℝ)^ρ := by rw [Nat.cast_one]; linarith [G.large]
    refine ⟨1,by decide,high,copies 1 (by decide) high P le,?_⟩
    rw [one_mul]
    apply E sm M P d deg
    · intro r hr
      by_contra nz
      exact hr (Nat.eq_zero_of_le_zero ((max r nz).trans hz.le))
    · rw [sum_filter]
      simpa only [gradient,Typed.weights,dite_eq_left hz,ite_smul,zero_smul] using active
  let Z := T.row z hz
  let w := PowerSeries.coeff 0 (M.filterSide cat true)
  let c := fun r => w*T.weights z Q r
  have act : gradient c (homogeneousComponent (d+1) P) ≠ 0 := by
    have nz : w ≠ 0 := filterNonzero M cat qp true
    simpa only [c,gradient,Finset.smul_sum,mul_smul] using smul_ne_zero nz active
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
  have pos : 0 < G.u a j := by exact_mod_cast (zero_lt_one.trans_le (G.large.trans low))
  have zero : PowerSeries.coeff (G.u a j*Q) (M.filterSide cat true) = 0 := by
    by_contra nz
    have lt := small M _ nz
    rw [Nat.cast_mul] at lt
    exact lt.not_ge (mul_le_mul_of_nonneg_right low (Nat.cast_nonneg _))
  exact ⟨G.u a j,pos,high,copies _ pos high P le,detect P _ d _ _ deg zero nonzero⟩
end Detection

variable {K : Type*} [Field K] [NumberField K] {α : K}
  {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D p : ℕ} {ρ δ m η : ℝ}

/-- Coefficient costs and denominator clearing at the given Q. -/
theorem clearStepAtQ [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p) :
    ∃ (J : ℕ) (cat : Catalogue S (A.columns.poles D) (boxes S J)) (C : ℕ),
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∀ (P : MvPolynomial I ℤ), 0 < P.totalDegree → P.totalDegree ≤ D →
      ∀ z : I, ActiveRow A.typed (ratPoly P) (P.totalDegree-1) z Q →
      ∃ (M : Mesh S J Q δ ρ m) (u : ℕ),
        0 < u ∧ (u:ℝ) ≤ 2*(Q:ℝ)^ρ ∧
        let x := u*Q
        let R := Tx x (M.filterSide cat true) (M.plus A.columns) (ratPoly P)
        Cleared P Q C x (widthAt η Q) R
          ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input A.columns) (ratPoly P))
          (PowerSeries.C (coeff 0 (M.filterSide cat false)) * MvPolynomial.aeval (input A.columns) R) := by
  obtain ⟨J,cat,q₀,detect⟩ := detectionAtQ hs h dp A.typed
  obtain ⟨K,cost⟩ := uniformCost (ρ := ρ) (δ := δ) (m := m) cat A growth D
  let C := 3*K
  refine ⟨J,cat,C,?_⟩
  filter_upwards [eventually_ge_atTop q₀, fitSquare h, eventually_ge_atTop (2:ℕ)] with Q big sq large
  intro sm P pos le z row
  have qp : 0 < Q := by omega
  have deg : P.totalDegree = P.totalDegree-1+1 := by omega
  obtain ⟨M,u,up,high,win,nz,drop⟩ :=
    detect Q big sm (ratPoly P) _ ((ratDegree P).trans deg) ((ratDegree P).le.trans le) z row
  have room := sq u up high
  let R := Tx (u*Q) (M.filterSide cat true) (M.plus A.columns) (ratPoly P)
  have rd : R.totalDegree+1 = P.totalDegree := congrArg (·+1) drop |>.trans deg.symm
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
  refine ⟨M,u,up,high,win,room,nz,rd,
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

/-- Onestep with the degree, height and local estimates at the given Q. -/
theorem onestepAtQ [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ (J : ℕ) (cat : Catalogue S (A.columns.poles D) (boxes S J)) (C : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∀ (P : MvPolynomial I ℤ), 0 < P.totalDegree → P.totalDegree ≤ D →
      ∀ z : I, ActiveRow A.typed (ratPoly P) (P.totalDegree-1) z Q →
      ∃ (M : Mesh S J Q δ ρ m) (u : ℕ),
        0 < u ∧ (u:ℝ) ≤ 2*(Q:ℝ)^ρ ∧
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
  obtain ⟨J,cat,C,step⟩ := clearStepAtQ hs h dp A growth
  obtain ⟨ε,pos,move⟩ := propagate ne ex (placePower K C)
  let b := filterScale K cat
  obtain ⟨T₀,tp,cap⟩ := tailCeiling ne (placePower K (filterPower cat))
  obtain ⟨q₀,ready⟩ := eventually_atTop.1 ((logLoss h.bounds.1 pos (overhead K C)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop b).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((b*T₀)^2))))
  refine ⟨J,cat,C,ε,pos,?_⟩
  filter_upwards [step,eventually_ge_atTop q₀] with Q pick big
  intro sm P Ppos deg z row
  obtain ⟨M,u,up,high,cleared⟩ := pick sm P Ppos deg z row
  obtain ⟨⟨large,lq,wp,loss⟩,bq,scale⟩ := ready Q big
  have qp : 0 < Q := by omega
  obtain ⟨d,dpos,bd,clear,P',eq,nz,drop,height⟩ := cleared.clear
  refine ⟨M,u,up,high,cleared.copy,cleared.fit.1,cleared.fit.2,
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

end
end I4Descenso
