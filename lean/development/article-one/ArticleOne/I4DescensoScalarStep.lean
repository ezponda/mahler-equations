import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoScalarPoly
import ArticleOne.I4DescensoBandSchedule

namespace I4Descenso.Scalar
open ArticleI NumberField MvPolynomial Finset Real Filter Mesh
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {α : K}
variable {S : Alphabet} {I : Type} [Fintype I] [Nonempty I]
variable {p D : ℕ} {ρ δ m η : ℝ}

/-- The sum of the actual rational columns in the completion at v. -/
def scalarValue (A : Data S I) (α : K) (v : Place K) : completion K v :=
  ∑ i, completedValue (input A.columns) α v i

omit [Nonempty I] in
theorem polyVal_sumPoly {E : Type*} [NormedField E] [CharZero E]
    (Y : I → PS) (a : E) (P : Polynomial ℤ) :
    polyVal Y (sumPoly ℤ P) a = P.eval₂ (Int.castRingHom E) (∑ i, valueAt a (Y i)) := by
  rw [polyVal,ratPoly,sumPoly_map]
  let e := (MvPolynomial.aeval (fun i => valueAt a (Y i)) : MP I →ₐ[ℚ] E).toRingHom
  change e (Polynomial.eval₂ C (sigma ℚ) (P.map (Int.castRingHom ℚ))) = _
  rw [Polynomial.hom_eval₂,Polynomial.eval₂_map]
  have h : (e.comp C).comp (Int.castRingHom ℚ) = Int.castRingHom E :=
    RingHom.ext fun n => by simp [e]
  rw [h]
  simp [e,sigma]

omit [Nonempty I] in
theorem observed_sumPoly (A : Data S I) (P : Polynomial ℤ) (α : K) (v : Place K) :
    observed (input A.columns) (sumPoly ℤ P) α v =
      ‖P.eval₂ (Int.castRingHom (completion K v)) (scalarValue A α v)‖ := by
  cases v with
  | inl v => exact congrArg norm (polyVal_sumPoly _ (v.embedding α) P)
  | inr v =>
    let φ := FinitePlace.embedding (K := K) v.maximalIdeal
    let _ := charZero_of_injective_ringHom φ.injective
    exact congrArg norm (polyVal_sumPoly _ (φ α) P)

omit [Nonempty I] in
/-- With one column per type, its nonzero weight gives the active derivative.
The maximal conductor is fixed before choosing Q. -/
theorem sumPoly_active (A : Data S I) (distinct : Function.Injective A.kind)
    (P : Polynomial ℤ) (positive : 0 < P.natDegree) {z : I} (Q : ℕ)
    (max : ∀ i, A.columns.f i ≤ A.columns.f z) (weight : A.c z Q ≠ 0) :
    ActiveRow A.typed (ratPoly (sumPoly ℤ P)) ((sumPoly ℤ P : MvPolynomial I ℤ).totalDegree - 1) z Q := by
  refine ⟨fun i _ => max i,?_⟩
  have nat : (P.map (Int.castRingHom ℚ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective (Int.castRingHom ℚ) from Int.cast_injective) P
  have top : (sumPoly ℤ P : MvPolynomial I ℤ).totalDegree - 1 + 1 =
      (P.map (Int.castRingHom ℚ)).natDegree := by rw [sumPoly_degree z,nat]; omega
  rw [top,ratPoly,sumPoly_map,gradient]
  have e (i : I) : A.typed.weights z Q i = if i = z then A.c i Q else 0 := by
    rw [A.weights]
    by_cases h : i = z
    · subst i; simp
    · have hkind : A.kind i ≠ A.kind z := fun eq => h (distinct eq)
      simp [h,hkind]
  simp only [e,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_eq_left]
  exact smul_ne_zero weight (derivative_sumPoly _ (nat.symm ▸ positive) z)

/-- The scalar descent output, with Q already exhibiting one nonzero weight
of a type of maximal conductor. -/
theorem scalarStepAtQ [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (distinct : Function.Injective A.kind) (ne : α ≠ 0)
    (ex : ∃ v : Place K, mag v α < 1) :
    ∃ C : ℕ, ∀ P : Polynomial ℤ, 0 < P.natDegree → P.natDegree ≤ D →
      (∀ v : Place K, mag v α < 1 → P.eval₂ (Int.castRingHom (completion K v)) (scalarValue A α v) = 0) →
      ∀ᶠ Q : ℕ in atTop, Q.primeFactors ⊆ S →
      ∀ z : I, (∀ i, A.columns.f i ≤ A.columns.f z) → A.c z Q ≠ 0 →
      ∃ q : Polynomial ℤ, q ≠ 0 ∧ q.natDegree+1 = P.natDegree ∧
        uniHeight q ≤ heightZ (sumPoly ℤ P : MvPolynomial I ℤ) + C * log Q ∧
        ∀ v : Place K, mag v α < 1 →
          ‖q.eval₂ (Int.castRingHom (completion K v)) (scalarValue A α v)‖ ≤
            mag v α^((widthAt η Q:ℝ)/2) := by
  obtain ⟨J,cat,C,ε,ep,step⟩ := onestepAtQ hs h dp A growth ne ex
  refine ⟨C,?_⟩
  intro P pos deg vanishes
  let R : MvPolynomial I ℤ := sumPoly ℤ P
  filter_upwards [step,logLoss h.bounds.1 ep (heightZ R)] with Q pick loss
  intro smooth z max weight
  have degree : R.totalDegree = P.natDegree := sumPoly_degree z
  obtain ⟨M,u,_,_,_,_,_,d,_,_,_,R',eq,nz,drop,size,small⟩ :=
    pick smooth R (degree.symm ▸ pos) (degree.symm ▸ deg) z
      (sumPoly_active A distinct P pos Q max weight)
  let q := axis z R'
  have rq : R' = sumPoly ℤ q := cleared_sumPoly z (u*Q) (M.filterSide cat true)
    (M.plus A.columns) P d R' eq
  have qnz : q ≠ 0 := by
    intro e
    rw [rq,e,map_zero] at nz
    exact nz rfl
  have dq : q.natDegree + 1 = P.natDegree := by
    rw [rq,sumPoly_degree z,degree] at drop
    exact drop
  have heightNonneg : 0 ≤ heightZ R := by
    unfold heightZ
    exact Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
  have hsize : heightZ R ≤ ε * (widthAt η Q:ℝ) :=
    (le_mul_of_one_le_right heightNonneg loss.2.1).trans loss.2.2.2
  have results := small hsize (by
    intro v hv
    change observed (input A.columns) (sumPoly ℤ P) α v ≤ _
    rw [observed_sumPoly,vanishes v hv,norm_zero]
    exact pow_nonneg (mag_pos v ne).le _)
  refine ⟨q,qnz,dq,(axis_height z R').trans size,?_⟩
  intro v hv
  simpa only [rq,observed_sumPoly] using results v hv

def supportedWeights (A : Data S I) (i : I) : Set ℕ :=
  {Q | 0 < Q ∧ Q.primeFactors ⊆ S ∧ A.c i Q ≠ 0}

theorem scalarStepUnbounded [ExternalInput.Evertse] (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (dp : 0 < D) (A : Data S I) (growth : A.WeightBound p)
    (distinct : Function.Injective A.kind) (infinite : ∀ i, (supportedWeights A i).Infinite)
    (ne : α ≠ 0) (ex : ∃ v : Place K, mag v α < 1) :
    ∃ C : ℕ, ∀ P : Polynomial ℤ, 0 < P.natDegree → P.natDegree ≤ D →
      (∀ v : Place K, mag v α < 1 → P.eval₂ (Int.castRingHom (completion K v)) (scalarValue A α v) = 0) →
      ∀ L : ℕ, ∃ Q ≥ L, ∃ q : Polynomial ℤ, q ≠ 0 ∧ q.natDegree+1 = P.natDegree ∧
        uniHeight q ≤ heightZ (sumPoly ℤ P : MvPolynomial I ℤ) + C * log Q ∧
        ∀ v : Place K, mag v α < 1 →
          ‖q.eval₂ (Int.castRingHom (completion K v)) (scalarValue A α v)‖ ≤
            mag v α^((widthAt η Q:ℝ)/2) := by
  obtain ⟨C,step⟩ := scalarStepAtQ hs h dp A growth distinct ne ex
  obtain ⟨z,_,maximal⟩ := exists_max_image univ A.columns.f univ_nonempty
  refine ⟨C,?_⟩
  intro P pos deg zero L
  obtain ⟨B,hB⟩ := eventually_atTop.1 (step P pos deg zero)
  obtain ⟨Q,hQ,large⟩ := (infinite z).exists_gt (max L B)
  obtain ⟨_,supported,weight⟩ := hQ
  exact ⟨Q,(le_max_left _ _).trans large.le,hB Q ((le_max_right _ _).trans large.le) supported z
    (fun i => maximal i (mem_univ i)) weight⟩

end
end I4Descenso.Scalar
