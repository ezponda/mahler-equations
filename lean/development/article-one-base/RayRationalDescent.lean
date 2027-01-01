import OperatorSeries
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! Rational descent retaining the same one-base direction. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset
open Polynomial
variable {S : Alphabet}

/-- A polynomial unit at zero admits a rational multiple which is still
a unit at zero. Removing the trailing power of the variable preserves
divisibility by the original denominator. -/
theorem rayRationalMultiple (D : Polynomial K) (unit : D.coeff 0 = 1) :
    ∃ E : Polynomial ℚ, E.coeff 0 = 1 ∧ D ∣ E.map (algebraMap ℚ K) := by
  let m := algebraMap ℚ K
  have nD : D ≠ 0 := by intro z; simp [z] at unit
  let : Algebra.IsAlgebraic ℚ K := algebraicClosure.isAlgebraic ℚ ℂ
  obtain ⟨P,np,C,eq⟩ := Polynomial.exists_dvd_map_of_isAlgebraic (R := ℚ) nD
  have np' : P.map m ≠ 0 := by
    intro z
    exact np ((Polynomial.map_injective m m.injective) (z.trans (Polynomial.map_zero m).symm))
  let k := P.natTrailingDegree
  obtain ⟨P₀,ep⟩ := Polynomial.X_pow_dvd_iff.mpr
    (fun _ hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi :
      ∀ i < k, P.coeff i = 0)
  have nc : C ≠ 0 := by
    intro z
    exact np' (eq.trans (by rw [z,mul_zero]))
  have kd : D.natTrailingDegree = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by simp [unit]))
  have kc : k ≤ C.natTrailingDegree := by
    have low : k ≤ (P.map m).natTrailingDegree :=
      Polynomial.le_natTrailingDegree np' (fun i hi => by
        rw [Polynomial.coeff_map,Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi,map_zero])
    rwa [eq,Polynomial.natTrailingDegree_mul nD nc,kd,zero_add] at low
  obtain ⟨C₀,ec⟩ := Polynomial.X_pow_dvd_iff.mpr
    (fun _ hi => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hi.trans_le kc) :
      ∀ i < k, C.coeff i = 0)
  have ep₀ : P₀.coeff 0 ≠ 0 := by
    have h := coeff_natTrailingDegree_ne_zero.mpr np
    change P.coeff k ≠ 0 at h
    rw [ep] at h
    exact fun zero => h (by simpa only [zero_add] using (Polynomial.coeff_X_pow_mul P₀ k 0).trans zero)
  have dvd₀ : P₀.map m = D*C₀ := by
    apply mul_left_cancel₀ (pow_ne_zero k (Polynomial.X_ne_zero (R := K)))
    calc
      _ = P.map m := by rw [ep,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
      _ = _ := by rw [eq,ec]; ac_rfl
  refine ⟨Polynomial.C (P₀.coeff 0)⁻¹ * P₀,by simp [ep₀],?_⟩
  refine ⟨Polynomial.C (m (P₀.coeff 0)⁻¹)*C₀,?_⟩
  rw [Polynomial.map_mul,Polynomial.map_C,dvd₀]
  ac_rfl

/-- Operator polynomials on one direction use only integer powers of the
actual base corresponding to that direction. -/
def alongDirection (u : S →₀ ℕ) : Polynomial K →ₐ[K] MvPolynomial S K :=
  Polynomial.aeval (rayMonomial S u)

theorem indexDirectionPower (u : S →₀ ℕ) (n : ℕ) :
    index S (n • u) = (index S u)^n := by
  induction n with
  | zero => simp [index]
  | succ n ih => rw [succ_nsmul,indexAdd,ih,pow_succ]

theorem alongDirection_action (u : S →₀ ℕ) (D : Polynomial K) (v : Series) :
    applyOp S (alongDirection u D) v = ∑ n ∈ D.support, D.coeff n • V ((index S u)^n) v := by
  let A : MvPolynomial S K →+ Series :=
    { toFun := fun P => applyOp S P v
      map_zero' := opZero v
      map_add' := fun P Q => opAdd P Q v }
  have eq (n : ℕ) (c : K) :
      A (alongDirection u (Polynomial.monomial n c)) = c • V ((index S u)^n) v := by
    change applyOp S (alongDirection u (Polynomial.monomial n c)) v = _
    rw [alongDirection,Polynomial.aeval_monomial,rayMonomial,MvPolynomial.monomial_pow,one_pow]
    have mono : (algebraMap K (MvPolynomial S K) c)*MvPolynomial.monomial (n • u) 1 =
        MvPolynomial.monomial (n • u) c := by
      rw [MvPolynomial.algebraMap_eq,MvPolynomial.C_mul_monomial,mul_one]
    rw [mono,← indexDirectionPower]
    by_cases hc : c = 0
    · simp [hc,opZero]
    · simp [applyOp,hc,MvPolynomial.support_monomial]
  change A (alongDirection u D) = _
  conv_lhs => rw [← Polynomial.sum_monomial_eq D]
  simp only [Polynomial.sum,map_sum,eq]

theorem alongDirection_constant (u : S →₀ ℕ) (D : Polynomial K) (hu : u ≠ 0) :
    MvPolynomial.constantCoeff (alongDirection u D) = D.coeff 0 := by
  let c : MvPolynomial S K →ₐ[K] K :=
    { toRingHom := MvPolynomial.constantCoeff
      commutes' := fun a => MvPolynomial.constantCoeff_C S a }
  have f : MvPolynomial.constantCoeff (rayMonomial S u) = 0 := by
    simp [rayMonomial,MvPolynomial.constantCoeff_monomial,hu]
  have h : c.comp (alongDirection u) = Polynomial.aeval (0 : K) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply,alongDirection,Polynomial.aeval_X]
    exact f
  change (c.comp (alongDirection u)) D = D.coeff 0
  rw [h,Polynomial.aeval_def,Polynomial.eval₂_at_zero]
  rfl

theorem alongDirection_nonzero (u : S →₀ ℕ) {D : Polynomial K} (unit : D.coeff 0 = 1)
    (hu : u ≠ 0) : alongDirection u D ≠ 0 := by
  intro z
  have h := alongDirection_constant u D hu
  rw [z,map_zero,unit] at h
  exact zero_ne_one h

/-- The rational polynomial in the same smooth direction. -/
def rationalDirection (u : S →₀ ℕ) : Polynomial ℚ →ₐ[ℚ] MvPolynomial S ℚ :=
  Polynomial.aeval (MvPolynomial.monomial u 1)

theorem rationalDirection_map (u : S →₀ ℕ) (E : Polynomial ℚ) :
    rationalOp (rationalDirection u E) = alongDirection u (E.map (algebraMap ℚ K)) := by
  induction E using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [rationalOp,map_add,Polynomial.map_add] at *
    rw [hp,hq]
  | monomial n c =>
    simp [rationalDirection,rationalOp,alongDirection,rayMonomial,Polynomial.aeval_monomial,
      MvPolynomial.algebraMap_eq]

/-- A normalized equation on one direction can be decomposed into
rational atoms on the same direction. -/
theorem directionalAtomSpan (hs : PrimeSet S) (u : S →₀ ℕ) (hu : u ≠ 0)
    (D : Polynomial K) (unit : D.coeff 0 = 1) {f : Series}
    (zf : PowerSeries.constantCoeff f = 0)
    (rhs : AllowedRHS (applyOp S (alongDirection u D) f)) :
    ∃ E : Polynomial ℚ, E.coeff 0 = 1 ∧
      f ∈ Submodule.span K {h : Series | atomSolution (rationalDirection u E) h} := by
  obtain ⟨E,eunit,W,eq⟩ := rayRationalMultiple D unit
  let P := rationalDirection u E
  let E' := E.map (algebraMap ℚ K)
  have scalar : E'.coeff 0 = 1 := by simp [E',eunit]
  have pe : rationalOp P = alongDirection u E' := rationalDirection_map u E
  have punit : MvPolynomial.constantCoeff (rationalOp P) = 1 := by
    rw [pe,alongDirection_constant u _ hu,scalar]
  have nz : rationalOp P ≠ 0 := pe.symm ▸ alongDirection_nonzero u scalar hu
  have allowed : AllowedRHS (applyOp S (rationalOp P) f) := by
    have een : E' = D*W := eq
    rw [pe,een,map_mul,mul_comm,opMul hs _ _ zf]
    exact allowedOp hs _ rhs
  obtain ⟨g,mem,zg,eg⟩ := atomLift hs punit
    (show applyOp S (rationalOp P) f ∈ Submodule.span K integralAtoms from
      atomsSpan.symm ▸ rationalSeedSpace allowed)
  exact ⟨E,eunit,(uniqueness hs nz (zg.trans zf.symm) eg) ▸ mem⟩

/-- Every solution of a unit equation in a single direction vanishes
in the quotient by rational-coefficient ray solutions. The rational
multiple and the coordinate descent both use the same direction. -/
theorem rayClass_of_direction (hs : PrimeSet S) (u : S →₀ ℕ) (hu : u ≠ 0)
    (D : Polynomial K) (unit : D.coeff 0 = 1) {f : Series}
    (zf : PowerSeries.constantCoeff f = 0)
    (rhs : AllowedRHS (applyOp S (alongDirection u D) f)) : rayClass f = 0 := by
  obtain ⟨E,eunit,mem⟩ := directionalAtomSpan hs u hu D unit zf rhs
  let P := rationalDirection u E
  let E' := E.map (algebraMap ℚ K)
  have scalar : E'.coeff 0 = 1 := by simp [E',eunit]
  have pe : rationalOp P = alongDirection u E' := rationalDirection_map u E
  have punit : MvPolynomial.constantCoeff (rationalOp P) = 1 := by
    rw [pe,alongDirection_constant u _ hu,scalar]
  have base : 2 ≤ index S u := by
    by_contra! h
    have e : index S u = index S (0 : S →₀ ℕ) := by
      have z : index S (0 : S →₀ ℕ) = 1 := by simp [index]
      have := indexPos hs u
      omega
    exact hu (indexInj hs e)
  have space : Submodule.span K {h : Series | atomSolution P h} ≤ LinearMap.ker rayClass := by
    apply Submodule.span_le.mpr
    intro h hh
    change atomSolution P h at hh
    obtain ⟨sol,rat⟩ := atomSolutionData hs punit hh
    have a : AllowedRHS (applyOp S (alongDirection u E') h) := by
      rw [← pe]
      exact seedSpaceAllowed (atomData hh.2).1
    have ray : rayEquation h := ⟨index S u,E',base,scalar,alongDirection_action u E' h ▸ a⟩
    change raySpace.mkQ (cl h) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨h,⟨⟨S,sol⟩,rat,ray⟩,rfl⟩)
  exact space mem

end ArticleI.Manuscript
