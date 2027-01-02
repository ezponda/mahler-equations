import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoColumn
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries MvPolynomial
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I] {D : ℕ} {ρ δ m η : ℝ}

theorem detectRegular [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (L : Columns S I) (N K₀ F : ℕ) [NeZero N] :
    ∃ (J : ℕ) (cat : Catalogue S (L.poles D) (boxes S J)),
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∃ (M : Mesh S J Q δ ρ m) (G : Nodes M cat I N K₀ F),
      ∀ (P : MP I) (d : ℕ), P.totalDegree = d+1 → P.totalDegree ≤ D →
      ∀ (f : ℕ) [NeZero f], f ∣ N →
      ∀ (i : (chosenSeeds f).I) (k : Fin (K₀+1)) (c : I → ℚ),
      (∀ r, pderiv r (homogeneousComponent (d+1) P) ≠ 0 →
        (L.f r = 0 ∧ c r = 0) ∨ ∃ R : RegularType L r N K₀ F, R.g ≤ f ∧ c r = R.hit i k Q) →
      gradient c (homogeneousComponent (d+1) P) ≠ 0 →
      ∃ a j, let x := G.u a j*Q
             let R := Tx x (M.filterSide cat true) (M.plus L) P
             Copies x (widthAt η Q)
               ((M.filterSide cat true*M.filterSide cat false)*MvPolynomial.aeval (input L) P)
               (PowerSeries.C (PowerSeries.coeff 0 (M.filterSide cat false)) *
                 MvPolynomial.aeval (input L) R) ∧ R ≠ 0 ∧ R.totalDegree = d := by
  obtain ⟨J,cat,win⟩ := regularWindow hs h dp L N K₀ F
  refine ⟨J,cat,?_⟩
  filter_upwards [win,columnTrace hs h cat L N K₀ F,eventually_gt_atTop (0:ℕ)] with Q window trace qp
  intro sm
  obtain ⟨M,G,read⟩ := window sm
  refine ⟨M,G,?_⟩
  intro P d deg le f inst hf i k c typed active
  let w := PowerSeries.coeff 0 (M.filterSide cat true)
  apply read P d deg le f hf i k (fun r => w*c r)
  · intro r nonzero
    rcases typed r nonzero with ⟨e,z⟩|⟨R,lt,hit⟩
    · have zero : G.read L r = 0 := by
        funext a j
        simp only [Nodes.read,G.kill a j L r e,Rat.cast_zero,Pi.zero_apply]
      rw [zero,z,mul_zero,Rat.cast_zero]
      exact .zero
    rw [hit]
    apply trace sm M G f i k r R lt
    exact (le_sup (f := fun t => L.order t+1) (mem_univ r)).trans
      (Nat.le_mul_of_pos_left _ dp)
  · have nz : w ≠ 0 := filterNonzero M cat qp true
    have result := smul_ne_zero nz active
    simpa only [gradient,Finset.smul_sum,mul_smul] using result
end
end I4Descenso
