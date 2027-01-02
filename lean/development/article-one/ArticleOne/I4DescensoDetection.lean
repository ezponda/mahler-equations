import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoRank
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D : ℕ} {ρ δ m η : ℝ}
  {N K₀ F : ℕ} [NeZero N] {L : Columns S I}

theorem detection [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (T : Typed L N K₀ F) :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)) (q₀ : ℕ),
      ∀ band : ℕ → Prop, (∀ Q, band Q → q₀ ≤ Q ∧ Q.primeFactors ⊆ S) → T.rank band →
      ∀ (P : MP I) (d : ℕ), P.totalDegree = d+1 → P.totalDegree ≤ D →
      ∃ Q, band Q ∧ ∃ (M : Mesh S J Q δ ρ m) (u : ℕ), 0 < u ∧ (u:ℝ) ≤ 2*(Q:ℝ)^ρ ∧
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
  intro band large rank P d deg le
  obtain ⟨z,Q,inBand,max,active⟩ := T.select band rank P d deg
  obtain ⟨lo,sm⟩ := large Q inBand
  obtain ⟨window,E,grid,trace,small,qp⟩ := threshold Q lo
  obtain ⟨M,_,copies⟩ := window sm
  obtain ⟨G⟩ := grid M
  refine ⟨Q,inBand,M,?_⟩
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
end
end I4Descenso
