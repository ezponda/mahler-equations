import BandQuotient
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.Norm.Basic

/-! Degree bounds for the field norm in a rational transcendence-basis coordinate. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

/-- The determinant has degree at most the matrix size times a uniform
entry degree bound. This uses the actual determinant over the polynomial ring. -/
theorem bandPolynomialDetDegree {L I : Type} [Field L] [Fintype I] [DecidableEq I]
    (M : Matrix I I (Polynomial L)) (H : ℕ) (bound : ∀ i j, (M i j).natDegree ≤ H) :
    M.det.natDegree ≤ Fintype.card I * H := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, H := sum_le_sum (fun i _ => bound (σ i) i)
    _ = _ := by simp

section Norm

variable {L F I S : Type} [Field L] [Field F] [Fintype I] [DecidableEq I]
    [Algebra (RatFunc L) F] [Algebra K L] [Algebra K F] [IsScalarTower K (RatFunc L) F]

private theorem bandPolynomialMatrixMulDegree
    (A B : Matrix I I (Polynomial L)) (H G : ℕ)
    (hA : ∀ i j, (A i j).natDegree ≤ H) (hB : ∀ i j, (B i j).natDegree ≤ G) (i j : I) :
    ((A*B) i j).natDegree ≤ H+G := by
  rw [Matrix.mul_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  exact fun k _ => Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hA i k) (hB k j))

/-- The same denominator used for the generator matrices works, to the
power `P.totalDegree`, for every polynomial `P`. The bound on the lifted
matrix entries is uniform in the coefficients of `P`. -/
theorem bandClearNormMatrix
    (b : Module.Basis I (RatFunc L) F) (x : S → F)
    (q : Polynomial L) (X : S → Matrix I I (Polynomial L)) (C : ℕ)
    (degQ : q.natDegree ≤ C) (degX : ∀ p i j, (X p i j).natDegree ≤ C)
    (generators : ∀ p, (X p).map (algebraMap (Polynomial L) (RatFunc L)) =
      algebraMap (Polynomial L) (RatFunc L) q • Algebra.leftMulMatrix b (x p))
    (P : MvPolynomial S K) :
    ∃ M : Matrix I I (Polynomial L), (∀ i j, (M i j).natDegree ≤ P.totalDegree*C) ∧
      M.map (algebraMap (Polynomial L) (RatFunc L)) =
        algebraMap (Polynomial L) (RatFunc L) q ^ P.totalDegree •
          Algebra.leftMulMatrix b (aeval x P) := by
  classical
  let j := algebraMap (Polynomial L) (RatFunc L)
  let W : MvPolynomial S K →+* Matrix I I (RatFunc L) :=
    (Algebra.leftMulMatrix b).toRingHom.comp (aeval x).toRingHom
  have weights (a : S →₀ ℕ) (c : K) :
      ∃ M : Matrix I I (Polynomial L), (∀ i j, (M i j).natDegree ≤ (a.sum fun _ e => e)*C) ∧
        M.map j = j q ^ (a.sum fun _ e => e) • W (monomial a c) := by
    induction a using Finsupp.induction with
    | zero =>
      let c' : Polynomial L := Polynomial.C (algebraMap K L c)
      refine ⟨Matrix.scalar I c',?_,?_⟩
      · intro i j
        by_cases eq : i = j <;> simp [Matrix.scalar,Matrix.diagonal,eq,c']
      · have val : W (monomial 0 c) = Matrix.scalar I (j c') := by
          change Algebra.leftMulMatrix b (aeval x (monomial 0 c)) = _
          rw [monomial_zero',aeval_C,IsScalarTower.algebraMap_apply K (RatFunc L) F]
          rw [AlgHom.commutes]
          change Matrix.scalar I (algebraMap K (RatFunc L) c) = Matrix.scalar I (j c')
          rfl
        rw [val]
        ext i k
        by_cases eq : i = k <;> simp [Matrix.map_apply,Matrix.scalar,Matrix.diagonal,eq]
    | single_add p e a off he ih =>
      obtain ⟨M,degM,eqM⟩ := ih
      have weight : (Finsupp.single p e + a).sum (fun _ n => n) =
          e + a.sum (fun _ n => n) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),Finsupp.sum_single_index]
        rfl
      have xp (n : ℕ) : ∀ i j : I, (((X p)^n) i j).natDegree ≤ n*C := by
        induction n with
        | zero => intro i j; by_cases eq : i = j <;> simp [Matrix.one_apply,eq]
        | succ k ih =>
          rw [pow_succ,Nat.succ_mul]
          exact bandPolynomialMatrixMulDegree _ _ _ _ ih (degX p)
      refine ⟨X p ^ e * M,?_,?_⟩
      · rw [weight,Nat.add_mul]
        exact bandPolynomialMatrixMulDegree _ _ _ _ (xp e) degM
      · have formula : monomial (Finsupp.single p e + a) c = (MvPolynomial.X p)^e * monomial a c := by
          rw [X_pow_eq_monomial,monomial_mul,one_mul]
        rw [formula,weight,map_mul,map_pow,Matrix.map_mul]
        have xpEq : (X p ^ e).map j = ((X p).map j)^e := by
          exact map_pow (j.mapMatrix) _ _
        have wx : W (MvPolynomial.X p) = Algebra.leftMulMatrix b (x p) := by
          change Algebra.leftMulMatrix b (aeval x (MvPolynomial.X p)) = _
          rw [aeval_X]
        rw [xpEq,generators,eqM,smul_pow,pow_add,smul_mul_smul_comm,wx]
  let H := P.totalDegree
  have lift (a : P.support) : ∃ M : Matrix I I (Polynomial L),
      (∀ i j, (M i j).natDegree ≤ H*C) ∧ M.map j = j q ^ H • W (monomial a.val (P.coeff a.val)) := by
    obtain ⟨M,degM,eqM⟩ := weights a.val (P.coeff a.val)
    let h := a.val.sum fun _ e => e
    have bound : h ≤ H := le_sup (f := fun a => a.sum fun _ e => e) a.property
    refine ⟨q^(H-h) • M,?_,?_⟩
    · intro i k
      change (q^(H-h) * M i k).natDegree ≤ H*C
      have dq := (Polynomial.natDegree_pow_le (p := q) (n := H-h)).trans (Nat.mul_le_mul_left _ degQ)
      exact Polynomial.natDegree_mul_le.trans
        ((Nat.add_le_add dq (degM i k)).trans (by rw [← Nat.add_mul,Nat.sub_add_cancel bound]))
    · rw [Matrix.map_smul' j _ _ j.map_mul,map_pow,eqM,smul_smul,← pow_add,Nat.sub_add_cancel bound]
  choose M degM eqM using lift
  refine ⟨∑ a : P.support, M a,?_,?_⟩
  · intro i j'
    rw [Matrix.sum_apply]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a _ => degM a i j')
  · have eq : P = ∑ a : P.support, monomial a.val (P.coeff a.val) :=
      P.as_sum.trans (sum_coe_sort P.support (fun a => monomial a (P.coeff a))).symm
    change j.mapMatrix (∑ a : P.support, M a) = j q ^ H • W P
    rw [map_sum,show (∑ a : P.support, j.mapMatrix (M a)) =
        ∑ a : P.support, j q ^ H • W (monomial a.val (P.coeff a.val)) from sum_congr rfl fun a _ => eqM a,
      ← smul_sum,← map_sum,← eq]

/-- A common denominator for the finitely many generator entries exists
in the rational function field itself. -/
theorem bandGeneratorMatrixDenominator [Fintype S]
    (b : Module.Basis I (RatFunc L) F) (x : S → F) :
    ∃ (q : Polynomial L) (X : S → Matrix I I (Polynomial L)), q ≠ 0 ∧
      ∀ p, (X p).map (algebraMap (Polynomial L) (RatFunc L)) =
        algebraMap (Polynomial L) (RatFunc L) q • Algebra.leftMulMatrix b (x p) := by
  classical
  let E := S × I × I
  let entry (a : E) := Algebra.leftMulMatrix b (x a.1) a.2.1 a.2.2
  let d (a : E) := (entry a).denom
  let q := ∏ a : E, d a
  let X (p : S) : Matrix I I (Polynomial L) := Matrix.of fun i j =>
    (∏ a ∈ (univ : Finset E).erase (p,i,j), d a) * (entry (p,i,j)).num
  refine ⟨q,X,prod_ne_zero_iff.mpr (fun a _ => (entry a).denom_ne_zero),?_⟩
  intro p
  ext i j
  let r := ∏ a ∈ (univ : Finset E).erase (p,i,j), d a
  let φ := algebraMap (Polynomial L) (RatFunc L)
  change φ (r*(entry (p,i,j)).num) = φ q * entry (p,i,j)
  have split : q = r*d (p,i,j) := (prod_erase_mul _ d (mem_univ (p,i,j))).symm
  rw [split,map_mul,map_mul,mul_assoc]
  congr 1
  have nz : φ (d (p,i,j)) ≠ 0 :=
    (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (entry (p,i,j)).denom_ne_zero
  exact ((div_eq_iff nz).mp (RatFunc.num_div_denom (entry (p,i,j)))).trans (mul_comm _ _)

/-- The order at infinity of the norm of a nonzero polynomial in the
coordinates is at most linear in its degree. Coefficients in `K` are
uniformly covered by the same constant. -/
theorem bandNormPolynomialIntDegree [Fintype S]
    (b : Module.Basis I (RatFunc L) F) (x : S → F) :
    ∃ C : ℕ, ∀ P : MvPolynomial S K, aeval x P ≠ 0 →
      |(Algebra.norm (RatFunc L) (aeval x P)).intDegree| ≤ (C : ℤ)*P.totalDegree := by
  classical
  obtain ⟨q,X,qNZ,gens⟩ := bandGeneratorMatrixDenominator b x
  let M := max q.natDegree ((univ : Finset (S × I × I)).sup (fun e => (X e.1 e.2.1 e.2.2).natDegree))
  have degX (p : S) (i j : I) : (X p i j).natDegree ≤ M :=
    (le_sup (f := fun e : S × I × I => (X e.1 e.2.1 e.2.2).natDegree)
      (mem_univ (p,i,j))).trans (le_max_right _ _)
  refine ⟨Fintype.card I*M,fun P nonzero => ?_⟩
  obtain ⟨A,height,clear⟩ := bandClearNormMatrix b x q X M (le_max_left _ _) degX gens P
  let φ := algebraMap (Polynomial L) (RatFunc L)
  let y := Algebra.norm (RatFunc L) (aeval x P)
  let d := q ^ (P.totalDegree * Fintype.card I)
  have yn : y ≠ 0 := (Algebra.norm_ne_zero_iff_of_basis b).mpr nonzero
  have dn : φ d ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ qNZ)
  have detEq : φ A.det = φ d * y := by
    rw [φ.map_det]
    change (A.map (algebraMap (Polynomial L) (RatFunc L))).det = φ d * y
    rw [clear,Matrix.det_smul,← pow_mul]
    dsimp only [d,y,φ]
    rw [map_pow,Algebra.norm_eq_matrix_det b]
  have asRatio : y = φ A.det / φ d := by rw [detEq,mul_comm,mul_div_cancel_right₀ _ dn]
  have an : φ A.det ≠ 0 := by rw [detEq]; exact mul_ne_zero dn yn
  have degreeA := bandPolynomialDetDegree A _ height
  have degreeD : d.natDegree ≤ P.totalDegree * Fintype.card I * M :=
    (Polynomial.natDegree_pow_le (p := q) (n := P.totalDegree * Fintype.card I)).trans
    (Nat.mul_le_mul_left _ (le_max_left q.natDegree _))
  rw [show Algebra.norm (RatFunc L) (aeval x P) = y from rfl,asRatio,RatFunc.intDegree_div an dn]
  change |(algebraMap (Polynomial L) (RatFunc L) A.det).intDegree -
    (algebraMap (Polynomial L) (RatFunc L) d).intDegree| ≤ _
  rw [RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
  have ua : (A.det.natDegree : ℤ) ≤ (Fintype.card I*M : ℕ)*P.totalDegree := by
    exact_mod_cast degreeA.trans_eq (by ac_rfl : _ = _)
  have ud : (d.natDegree : ℤ) ≤ (Fintype.card I*M : ℕ)*P.totalDegree := by
    exact_mod_cast degreeD.trans_eq (by ac_rfl : _ = _)
  exact abs_le.mpr ⟨by linarith [Int.natCast_nonneg A.det.natDegree],
    by linarith [Int.natCast_nonneg d.natDegree]⟩

/-- The order map in this rational parameter is additive on the unit group. -/
noncomputable def bandNormOrder (b : Module.Basis I (RatFunc L) F) : Additive Fˣ →+ ℤ where
  toFun y := (Algebra.norm (RatFunc L) (y.toMul : F)).intDegree
  map_zero' := by simp
  map_add' y z := by
    change (Algebra.norm (RatFunc L) ((y.toMul : F) * (z.toMul : F))).intDegree = _
    rw [map_mul,RatFunc.intDegree_mul]
    · exact (Algebra.norm_ne_zero_iff_of_basis b).mpr (Units.ne_zero _)
    · exact (Algebra.norm_ne_zero_iff_of_basis b).mpr (Units.ne_zero _)

/-- The rational parameter itself is detected with the extension degree. -/
theorem bandNormOrderParameter (b : Module.Basis I (RatFunc L) F) :
    bandNormOrder b (Additive.ofMul (Units.map (algebraMap (RatFunc L) F)
      (Units.mk0 (RatFunc.X : RatFunc L) (by exact RatFunc.X_ne_zero)))) = Fintype.card I := by
  change (Algebra.norm (RatFunc L) (algebraMap (RatFunc L) F RatFunc.X)).intDegree = _
  rw [Algebra.norm_algebraMap_of_basis b]
  generalize Fintype.card I = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero,
      ih,RatFunc.intDegree_X,Nat.cast_succ]

/-- The order of the norm also has a uniform linear bound on rational
functions presented in the fixed operator coordinates. -/
theorem bandNormOrderRationalDegree [Fintype S]
    (b : Module.Basis I (RatFunc L) F) (x : S → F) :
    ∃ C : ℕ, ∀ H (y : Fˣ), BandRationalDegree x H (y : F) →
      |bandNormOrder b (Additive.ofMul y)| ≤ (C : ℤ)*H := by
  obtain ⟨C,estimate⟩ := bandNormPolynomialIntDegree b x
  refine ⟨2*C,fun H y ⟨P,Q,dP,dQ,qNZ,eq⟩ => ?_⟩
  let ν := Algebra.norm (RatFunc L) (S := F)
  have pNZ : aeval x P ≠ 0 := by
    intro zero
    exact y.ne_zero (by simp [eq,zero])
  change |(ν (y : F)).intDegree| ≤ _
  have np := (Algebra.norm_ne_zero_iff_of_basis b).mpr pNZ
  have nq := (Algebra.norm_ne_zero_iff_of_basis b).mpr qNZ
  have ratio : ν (y : F) = ν (aeval x P) / ν (aeval x Q) := by
    apply (eq_div_iff nq).mpr
    rw [← map_mul,eq,div_mul_cancel₀ _ qNZ]
  rw [ratio,RatFunc.intDegree_div np nq]
  have p := (estimate P pNZ).trans (mul_le_mul_of_nonneg_left
    (show (P.totalDegree : ℤ) ≤ H by exact_mod_cast dP) (Int.natCast_nonneg C))
  have q := (estimate Q qNZ).trans (mul_le_mul_of_nonneg_left
    (show (Q.totalDegree : ℤ) ≤ H by exact_mod_cast dQ) (Int.natCast_nonneg C))
  have tri := abs_sub (ν (aeval x P)).intDegree (ν (aeval x Q)).intDegree
  exact tri.trans ((add_le_add p q).trans_eq (by push_cast; ring))

end Norm
end ArticleI.Manuscript
