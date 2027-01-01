import Exact.Rows

/-! A coefficientwise left inverse avoids extending scalars to the
fraction field. Each coefficient of a product uses a finite sum. -/
noncomputable section
namespace ArticleI
open MvPowerSeries

variable {S : Alphabet} {Y ι : Type}

theorem dualCoordinate [DecidableEq ι] {c : ι → Y → K}
    (h : LinearIndependent K c) (i : ι) :
    ∃ L : (Y → K) →ₗ[K] K, ∀ j, L (c j) = if j = i then 1 else 0 := by
  obtain ⟨g,hg⟩ := (Finsupp.linearCombination K c).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨(Finsupp.lapply i).comp g,?_⟩
  intro j
  have eq := LinearMap.congr_fun hg (Finsupp.single j 1)
  rw [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,LinearMap.id_apply] at eq
  rw [LinearMap.comp_apply,eq]
  simp [Finsupp.single_apply]

def project (L : (Y → K) →ₗ[K] K) (f : Y → RowRing S) : RowRing S :=
  fun a => L (fun y => coeff a (f y))

theorem projectCoeff (L : (Y → K) →ₗ[K] K) (f : Y → RowRing S) (a : S →₀ ℕ) :
    coeff a (project L f) = L (fun y => coeff a (f y)) := rfl

theorem projectMul (L : (Y → K) →ₗ[K] K) (P : RowRing S) (f : Y → RowRing S) :
    project L (fun y => P*f y) = P*project L f := by
  classical
  apply MvPowerSeries.ext
  intro a
  rw [projectCoeff,coeff_mul]
  have e : (fun y => coeff a (P*f y)) = ∑ b ∈ Finset.antidiagonal a,
      (coeff b.1 P) • (fun y => coeff b.2 (f y)) := by
    funext y
    simp [Finset.sum_apply,coeff_mul]
  rw [e,map_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_smul,smul_eq_mul,projectCoeff]

variable [Fintype ι]

theorem projectExtract {c : ι → Y → K} (h : LinearIndependent K c)
    (F : ι → RowRing S) (i : ι) :
    ∃ L : (Y → K) →ₗ[K] K, project L
      (fun y => ∑ j, F j * C (c j y)) = F i := by
  classical
  obtain ⟨L,hL⟩ := dualCoordinate h i
  refine ⟨L,?_⟩
  apply MvPowerSeries.ext
  intro a
  rw [projectCoeff]
  have e : (fun y => coeff a (∑ j, F j * C (c j y))) =
      ∑ j, coeff a (F j) • c j := by
    funext y
    simp [Finset.sum_apply,coeff_mul_C]
  rw [e,map_sum]
  simp [hL]

theorem coordinateCriterion {c : ι → Y → K} (h : LinearIndependent K c)
    (P : RowRing S) (A U : ι → RowRing S) (unit : ∀ i, IsUnit (U i)) :
    (∀ y, P ∣ ∑ i, A i * U i * C (c i y)) ↔ ∀ i, P ∣ A i := by
  constructor
  · intro hm i
    choose f hf using hm
    obtain ⟨L,eq⟩ := projectExtract h (fun j => A j * U j) i
    apply (unit i).dvd_mul_right.mp
    refine ⟨project L f,?_⟩
    rw [← projectMul,← eq]
    exact congrArg (project L) (funext hf)
  · intro ha y
    exact Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (ha i) _) _

theorem seedFree {c : ι → Y → K} (h : LinearIndependent K c)
    (A U : ι → RowRing S) (unit : ∀ i, IsUnit (U i))
    (zero : ∀ y, ∑ i, A i * U i * C (c i y) = 0) : ∀ i, A i = 0 := by
  intro i
  exact zero_dvd_iff.mp (((coordinateCriterion h 0 A U unit).mp
    (fun y => by rw [zero])) i)

theorem seedCriterion (hs : PrimeSet S) (P : MvPolynomial S K) (R : Series)
    (hz : PowerSeries.constantCoeff R = 0)
    (seed : ι → Series) (A : ι → MvPolynomial S K)
    (decomp : R = ∑ i, applyOp S (A i) (seed i))
    {c : ι → Indices S → K} (h : LinearIndependent K c)
    (U : ι → RowRing S) (unit : ∀ i, IsUnit (U i))
    (shape : ∀ i (y : Indices S), profile S y (seed i) = U i * C (c i y)) :
    (∃ f : Series, PowerSeries.constantCoeff f = 0 ∧ applyOp S P f = R) ↔
      ∀ i, ∃ B : MvPolynomial S K, MvPolynomial.constantCoeff B = 1 ∧ P ∣ B*A i := by
  rw [profileCriterion hs P R hz]
  have eq (y : Indices S) : profile S y R =
      ∑ i, (A i : RowRing S)*U i*C (c i y) := by
    rw [decomp,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [rowAction hs y.property,shape i y,mul_assoc]
  simp only [eq]
  exact (coordinateCriterion h _ (fun i => (A i : RowRing S)) U unit).trans
    (forall_congr' (fun i => localCriterion P (A i)))
end ArticleI
