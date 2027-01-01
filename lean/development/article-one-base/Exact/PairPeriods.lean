import Exact.SingletonContact
import Exact.PeriodBasis

/-! Discharge the support hypothesis for all ordered pairs of distinct
primes over the fixed algebraic coefficient field. -/
noncomputable section
namespace ArticleI

theorem pairPeriods (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    periodDecomposition p q := by
  intro I _ f hf li fix
  rcases splitSection hp hq hf fix with h|h
  · exact Or.inl h
  obtain ⟨T,L,x,y,D,A,u,v,ht,rfl,rfl,sub,sec,sl,eq,least⟩ := h
  let s : Axis T := ⟨x,y,fun e => ne (congrArg Subtype.val e),u,v,sl.1,sl.2.1⟩
  have unit : IsUnit (D : RowRing T) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPolynomial.coeff_coe,← MvPolynomial.constantCoeff_eq,(sectionPositive x sec).1]
    exact isUnit_one
  obtain ⟨U,inv⟩ := unit.exists_right_inv
  let r : PrimitiveBands s L f :=
    ⟨ht,fun i => (hf i).2.1,D,sec,s.inCone sub sl,sl,U,inv,A,least,eq⟩
  exact Or.inr (r.basis li)

theorem pairFixedContact (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    FixedContact {p,q} p := fixedFromPeriod hp hq (pairPeriods p q hp hq ne)

theorem pairContact (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    OrderOfContact {p,q} := pairOrder hp hq ne (pairFixedContact p q hp hq ne) (singletonFixed hq)
end ArticleI
