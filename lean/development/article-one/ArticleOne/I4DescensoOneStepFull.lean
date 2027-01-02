import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoPropagate
namespace I4Descenso
open ArticleI ArticleI.Manuscript NumberField Real Mesh Filter
open PowerSeries (coeff)
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {α : K}
  {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D p : ℕ} {ρ δ m η : ℝ}

theorem absorbFilter (K : Type*) [Field K] [NumberField K] (C Q d : ℕ) {b g T : ℝ}
    (large : 2 ≤ Q) (dp : d ≤ Q^C) (bp : 0 ≤ b) (bq : b ≤ Q)
    (gp : 0 ≤ g) (gt : g ≤ T) (scale : (b*T)^2 ≤ Q) :
    (b*g)^2 ≤ exp (overhead K C*log Q) ∧ d*b ≤ exp (overhead K C*log Q) := by
  have q : (1:ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have qp := zero_lt_one.trans_le q
  have e : (Q:ℝ)^(C+1) ≤ exp (overhead K C*log Q) := by
    have le : (↑(C+1):ℝ) ≤ overhead K C := by unfold overhead; push_cast; linarith
    have u := exp_le_exp.mpr (mul_le_mul_of_nonneg_right le (log_nonneg q))
    rwa [exp_nat_mul,exp_log qp] at u
  have dq : (d:ℝ) ≤ (Q:ℝ)^C := by exact_mod_cast dp
  rw [pow_succ] at e
  exact ⟨(pow_le_pow_left₀ (mul_nonneg bp gp) (mul_le_mul_of_nonneg_left gt bp) _).trans
    (scale.trans ((le_mul_of_one_le_left qp.le (one_le_pow₀ q)).trans e)),
    (mul_le_mul dq bq bp (by positivity)).trans e⟩

theorem onestep [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ (J : ℕ) (cat : Catalogue S (A.columns.poles D) (boxes S J)) (C : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ᶠ T : ℝ in atTop, ∀ U : ℝ, A.bandRank (logBand S T U) →
      ∀ P : MvPolynomial I ℤ, 0 < P.totalDegree → P.totalDegree ≤ D →
      ∃ Q, logBand S T U Q ∧ ∃ (M : Mesh S J Q δ ρ m) (u : ℕ),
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
  obtain ⟨J,cat,C,step⟩ := clearStep hs h dp A growth
  obtain ⟨ε,pos,move⟩ := propagate ne ex (placePower K C)
  let b := filterScale K cat
  obtain ⟨T₀,tp,cap⟩ := tailCeiling ne (placePower K (filterPower cat))
  obtain ⟨q₀,ready⟩ := eventually_atTop.1 ((logLoss h.bounds.1 pos (overhead K C)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop b).and
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop ((b*T₀)^2))))
  refine ⟨J,cat,C,ε,pos,?_⟩
  filter_upwards [step,tendsto_exp_atTop.eventually_ge_atTop (q₀:ℝ)] with T pick big
  intro U rank P Ppos deg
  obtain ⟨Q,band,M,u,up,high,cleared⟩ := pick U rank P Ppos deg
  have qp := band.1
  have limit := big.trans (exp_le_exp.mpr band.2.2.1)
  rw [exp_log (by exact_mod_cast qp)] at limit
  obtain ⟨⟨large,lq,wp,loss⟩,bq,scale⟩ := ready Q (Nat.cast_le.mp limit)
  obtain ⟨d,dpos,bd,clear,P',eq,nz,drop,height⟩ := cleared.clear
  refine ⟨Q,band,M,u,up,high,cleared.copy,cleared.fit.1,cleared.fit.2,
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
