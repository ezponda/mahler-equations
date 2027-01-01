import ArticleOne.I4ContactoPackingLocal
import ArticleStatements
open ArticleI ArticleI.Manuscript Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {I : Type} {S : Alphabet} (a : Family S I)

lemma familyUnit : IsUnit (a.D : RowRing S) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_coe,← MvPolynomial.constantCoeff_eq,a.unit]
  exact isUnit_one

def rows (i : I) : Data S (a.series i) where
  L := a.labels
  Q := a.D
  unit := by rw [a.unit];exact one_ne_zero
  N := a.numerator i
  eq := a.equation i
  U := fun l => ((familyUnit a).unit⁻¹).val * (a.numerator i l : RowRing S)
  row := by
    intro l
    rw [← mul_assoc,IsUnit.mul_val_inv,one_mul]

theorem exactSupport (n : ℕ) : support (rows a) n ↔ operatorSupport a n := by
  constructor
  · rintro ⟨i,l,b,e,h⟩
    exact ⟨i,l,(rows a i).U l,b,(mul_comm _ _).trans ((rows a i).row l),h,e⟩
  rintro ⟨i,l,B,b,h,nz,e⟩
  have eq : B = (rows a i).U l := (familyUnit a).mul_right_inj.mp
    ((mul_comm _ _).trans (h.trans ((rows a i).row l).symm))
  exact ⟨i,l,b,e,eq ▸ nz⟩

theorem solutions (i : I) : SolutionOn S (a.series i) := by
  refine ⟨a.primes,a.normalized i,a.D,?_,?_⟩
  · intro h
    have := a.unit
    simp [h] at this
  rw [a.equation,expression]
  apply seedSpaceAllowed
  exact Submodule.sum_mem _ (fun l _ => rationalSeedSpace (allowedOp a.primes _ (seedAllowed _)))
