import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoHeight
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries Mesh Filter Real
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D p : ℕ} {ρ δ m η : ℝ}

theorem clearStep [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p) :
    ∃ (J : ℕ) (cat : Catalogue S (A.columns.poles D) (boxes S J)) (C : ℕ),
      ∀ᶠ T : ℝ in atTop, ∀ U : ℝ, A.bandRank (logBand S T U) →
      ∀ P : MvPolynomial I ℤ, 0 < P.totalDegree → P.totalDegree ≤ D →
      ∃ Q, logBand S T U Q ∧ ∃ (M : Mesh S J Q δ ρ m) (u : ℕ),
        0 < u ∧ (u:ℝ) ≤ 2*(Q:ℝ)^ρ ∧
        let x := u*Q
        let R := Tx x (M.filterSide cat true) (M.plus A.columns) (ratPoly P)
        Cleared P Q C x (widthAt η Q) R
          ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input A.columns) (ratPoly P))
          (PowerSeries.C (coeff 0 (M.filterSide cat false)) * MvPolynomial.aeval (input A.columns) R) := by
  obtain ⟨J,cat,detect⟩ := printedDetection hs h dp A
  obtain ⟨K,cost⟩ := uniformCost (ρ := ρ) (δ := δ) (m := m) cat A growth D
  obtain ⟨q₀,fit⟩ := eventually_atTop.1 ((fitSquare h).and (eventually_ge_atTop (2:ℕ)))
  let C := 3*K
  refine ⟨J,cat,C,?_⟩
  filter_upwards [detect,Real.tendsto_exp_atTop.eventually_ge_atTop (q₀:ℝ)] with T pick big
  intro U rank P pos le
  have deg : P.totalDegree = P.totalDegree-1+1 := by omega
  obtain ⟨Q,band,M,u,up,high,win,nz,drop⟩ := pick U rank P _ deg le
  have qp := band.1
  have limit := big.trans (exp_le_exp.mpr band.2.2.1)
  rw [exp_log (by exact_mod_cast qp)] at limit
  obtain ⟨sq,large⟩ := fit Q (Nat.cast_le.mp limit)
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
  refine ⟨Q,band,M,u,up,high,win,room,nz,rd,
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
end
end I4Descenso
