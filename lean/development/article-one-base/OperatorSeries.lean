import BandStatements
import RaySplit

/-! The action of operator power series on normalized Taylor series. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
variable {S : Alphabet}

/-- The operator multiplies every primitive-index row. Synthesis includes
the normalization at Taylor index zero. -/
def operateRow (hs : PrimeSet S) (B : RowRing S) (f : Series) : Series :=
  (synthesize hs (fun y => B * profile S y f)).choose

theorem operateRow_zeroCoeff (hs : PrimeSet S) (B : RowRing S) (f : Series) :
    PowerSeries.constantCoeff (operateRow hs B f) = 0 :=
  (synthesize hs (fun y => B * profile S y f)).choose_spec.1

theorem operateRow_profile (hs : PrimeSet S) (B : RowRing S) (f : Series)
    {y : ℕ} (hy : PrimitiveIndex S y) :
    profile S y (operateRow hs B f) = B * profile S y f :=
  (synthesize hs (fun y => B * profile S y f)).choose_spec.2 ⟨y,hy⟩

/-- Linear dependence among operator rows becomes linear dependence of
their actions on the same seed. -/
def operatorSeries (hs : PrimeSet S) (f : Series) : RowRing S →ₗ[K] Series where
  toFun B := operateRow hs B f
  map_add' A B := by
    apply profileExt hs
    · rw [operateRow_zeroCoeff,map_add,operateRow_zeroCoeff,operateRow_zeroCoeff,add_zero]
    · intro y hy
      rw [operateRow_profile hs _ _ hy,map_add,operateRow_profile hs _ _ hy,
        operateRow_profile hs _ _ hy,add_mul]
  map_smul' c A := by
    apply profileExt hs
    · rw [operateRow_zeroCoeff,← PowerSeries.coeff_zero_eq_constantCoeff_apply,map_smul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,operateRow_zeroCoeff,smul_zero]
    · intro y hy
      rw [operateRow_profile hs _ _ hy,map_smul,operateRow_profile hs _ _ hy,smul_mul_assoc]
      rfl

theorem operateRow_polynomial (hs : PrimeSet S) (P : MvPolynomial S K) {f : Series}
    (zf : PowerSeries.constantCoeff f = 0) :
    operateRow hs (P : RowRing S) f = applyOp S P f := by
  apply profileExt hs
  · rw [operateRow_zeroCoeff,opNormalized _ zf]
  · intro y hy
    rw [operateRow_profile hs _ _ hy,rowAction hs hy]

theorem operateRow_polynomial_mul (hs : PrimeSet S) (P : MvPolynomial S K)
    (B : RowRing S) (f : Series) :
    applyOp S P (operateRow hs B f) = operateRow hs ((P : RowRing S) * B) f := by
  apply profileExt hs
  · rw [opNormalized _ (operateRow_zeroCoeff _ _ _),operateRow_zeroCoeff]
  · intro y hy
    rw [rowAction hs hy,operateRow_profile hs _ _ hy,operateRow_profile hs _ _ hy,mul_assoc]

theorem operateRow_from_inverse (hs : PrimeSet S) (D : MvPolynomial S K)
    (U : RowRing S) (inverse : U * (D : RowRing S) = 1) {f g : Series}
    (zf : PowerSeries.constantCoeff f = 0) (eq : applyOp S D f = g) :
    operateRow hs U g = f := by
  apply profileExt hs
  · rw [operateRow_zeroCoeff,zf]
  · intro y hy
    rw [operateRow_profile hs _ _ hy,← eq,rowAction hs hy,← mul_assoc,inverse,one_mul]

end ArticleI.Manuscript
