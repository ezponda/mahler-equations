import Exact.Divisibility
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Cancel the obstruction at the operator origin. The remaining operator
divides the original in its own alphabet, regardless of the seed conductors. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {S T : Alphabet} {L : Labels}

theorem divisorDescent (h : S ⊆ T) {P : MvPolynomial S K} (hp : P ≠ 0)
    {D : MvPolynomial T K} (hd : D ∣ widen h P) :
    ∃ Q : MvPolynomial S K, widen h Q = D ∧ Q ∣ P := by
  have inj : Function.Injective (includePrime h) := by
    intro i j e
    exact Subtype.ext (congrArg (fun x : T => x.val) e)
  have sub : (D.vars : Set T) ⊆ Set.range (includePrime h) := by
    intro x hx
    have d := mem_vars_iff_degreeOf_ne_zero.mp hx
    have v : x ∈ (widen h P).vars := by
      obtain ⟨E,e⟩ := hd
      have nz := widenNe h hp
      rw [e] at nz ⊢
      have nd := left_ne_zero_of_mul nz
      have ne := right_ne_zero_of_mul nz
      have eq : degreeOf x (D*E) = degreeOf x D + degreeOf x E := by
        simp_rw [degreeOf_eq_natDegree,map_mul,← renameEquiv_apply]
        rw [Polynomial.natDegree_mul] <;> simpa [-renameEquiv_apply, EmbeddingLike.map_eq_zero_iff]
      apply mem_vars_iff_degreeOf_ne_zero.mpr
      rw [eq]
      omega
    obtain ⟨y,_,e⟩ := Finset.mem_image.mp (vars_rename (includePrime h) P v)
    exact ⟨y,e⟩
  obtain ⟨Q,e⟩ := exists_rename_eq_of_vars_subset_range D (includePrime h) inj sub
  exact ⟨Q,e,(widenDvd h Q P).mp (by rw [widen,e]; exact hd)⟩

theorem cancelOrigin {P : MvPolynomial T K} (hp : P ≠ 0)
    {A : L → MvPolynomial T K}
    (loc : ∀ i, ∃ B : MvPolynomial T K, constantCoeff B = 1 ∧ P ∣ B*A i) :
    ∃ D U : MvPolynomial T K, constantCoeff D ≠ 0 ∧ P = D*U ∧ ∀ i, U ∣ A i := by
  choose B b using loc
  let G := ∏ i, B i
  have g : constantCoeff G = 1 := by simp [G,map_prod,fun i => (b i).1]
  obtain ⟨U,W,D,c,d,e⟩ := UniqueFactorizationMonoid.exists_reduced_factors P hp G
  have nz : D ≠ 0 := left_ne_zero_of_mul (d.symm ▸ hp : D*U ≠ 0)
  rw [← e,map_mul] at g
  refine ⟨D,U,left_ne_zero_of_mul (g.symm ▸ one_ne_zero : constantCoeff D * constantCoeff W ≠ 0),
    d.symm,?_⟩
  intro i
  have div : P ∣ G*A i := (b i).2.trans (mul_dvd_mul_right
    (Finset.dvd_prod_of_mem B (Finset.mem_univ i)) _)
  rw [← d,← e,mul_assoc] at div
  exact c.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left nz).mp div)

theorem normalizedOperator (hs : PrimeSet S) {P : MvPolynomial S K} (hp : P ≠ 0)
    {f : Series} (hz : PowerSeries.constantCoeff f = 0) (hr : AllowedRHS (applyOp S P f)) :
    ∃ Q : MvPolynomial S K, Q ∣ P ∧ constantCoeff Q ≠ 0 ∧ AllowedRHS (applyOp S Q f) := by
  obtain ⟨T,L,h,A,ht,hp',e,crit⟩ := scalarCriterion hs P hp hr
  have loc := crit.mp ⟨f,⟨hz,rfl,converges (S:=S) ⟨hs,hz,P,hp,hr⟩⟩,
    fun _ g => uniqueness hs hp (g.1.trans hz.symm) g.2.1⟩
  obtain ⟨D,U,unit,p,div⟩ := cancelOrigin hp' loc
  obtain ⟨Q,q,dvd⟩ := divisorDescent h hp (show D ∣ widen h P from ⟨U,p⟩)
  have hq : constantCoeff Q ≠ 0 := by
    rw [← q,widen,constantCoeff_rename] at unit
    exact unit
  choose B b using div
  have hu : U ≠ 0 := right_ne_zero_of_mul (p ▸ hp' : D*U ≠ 0)
  have eq : applyOp S Q f = expression T L B := by
    apply uniqueness ht hu ((opNormalized Q hz).trans (expressionAllowed ht B).1.symm)
    rw [← widenAction hs ht h Q hz,q,← opMul ht _ _ hz,mul_comm U D,← p,
      widenAction hs ht h P hz,e,expressionAction ht]
    exact congrArg (expression T L) (funext b)
  exact ⟨Q,dvd,hq,eq.symm ▸ expressionAllowed ht B⟩
end ArticleI
