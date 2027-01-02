import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.Strict212
import ArticleOne.I4ContactoAffinePlace
noncomputable section
namespace II221
open ArticleI ArticleI.Manuscript I4Contacto I4Contacto.Effective Finset MvPolynomial
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I]

def letterSeed : ArticleI.Label := ⟨1,one_pos,1,DirichletCharacter.isPrimitive_one_level_one,0⟩
def seeds : Labels := {some letterSeed}
def den (R : I → MvPolynomial S K) (i : I) := 1-R i
def other (R : I → MvPolynomial S K) (i : I) := ∏ j ∈ univ.erase i, den R j

def family (hs : PrimeSet S) (R : I → MvPolynomial S K)
    (nz : ∀ i, constantCoeff (R i) = 0)
    (f : I → Series) (norm : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (den R i) (f i) = basisSeed (some letterSeed)) :
    Family S I where
  primes := hs
  labels := seeds
  D := ∏ i, den R i
  unit := by simp [map_prod,den,nz]
  numerator i _ := other R i
  series := f
  normalized := norm
  equation i := by
    have e : ∏ j, den R j = other R i * den R i :=
      (Finset.prod_erase_mul _ _ (mem_univ i)).symm
    rw [e,opMul hs _ _ (norm i),eq]
    unfold expression
    rw [Finset.sum_eq_single (⟨some letterSeed,by simp [seeds]⟩ : ↥seeds)]
    · intro l _ ne
      exact (ne (Subtype.ext (by simpa [seeds] using l.property))).elim
    · simp
  conductor := by
    intro l h e
    have m := l.property
    rw [e] at m
    simp [seeds] at m
    subst h
    simp [letterSeed]

theorem words (R : MvPolynomial S K) (p : S) (L : ℕ)
    (cost : ∀ a ∈ R.support, 0 < a p ∧ index S a ≤ L)
    (B : RowRing S) (eq : B * (1-(R : RowRing S)) = 1)
    (e : Expn S) (ne : MvPowerSeries.coeff e B ≠ 0) :
    ∃ k : ℕ, k ≤ e p ∧ index S e ≤ L^k := by
  by_cases z : e = 0
  · subst e; exact ⟨0,by simp,by simp [index]⟩
  have E : B = 1+(R : RowRing S)*B := by
    rw [mul_sub,mul_one,mul_comm B] at eq
    exact sub_eq_iff_eq_add.mp eq
  have h : MvPowerSeries.coeff e ((R : RowRing S)*B) ≠ 0 := by
    conv at ne => arg 1; arg 2; rw [E]
    simpa [MvPowerSeries.coeff_one,z] using ne
  rw [MvPowerSeries.coeff_mul] at h
  obtain ⟨⟨a,b⟩,hab,u⟩ := exists_ne_zero_of_sum_ne_zero h
  simp only [MvPolynomial.coeff_coe] at u
  obtain ⟨pa,la⟩ := cost a (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul u))
  have ee : a+b = e := mem_antidiagonal.mp hab
  obtain ⟨k,hk,hb⟩ := words R p L cost B eq b (right_ne_zero_of_mul u)
  refine ⟨k+1,?_,?_⟩
  · rw [← ee,Finsupp.add_apply];omega
  · rw [← ee,indexAdd,pow_succ']
    exact Nat.mul_le_mul la hb
termination_by e p
decreasing_by rw [← ee,Finsupp.add_apply];omega
theorem strict [ExternalInput.Evertse] {α : K} (hs : PrimeSet S) (R : I → MvPolynomial S K)
    (p : S) (L : ℕ) (hp : 1 < p.val) (hl : p.val ≤ L)
    (cost : ∀ i, ∀ a ∈ (R i).support, 0 < a p ∧ index S a ≤ L)
    (f : I → Series) (norm : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, applyOp S (den R i) (f i) = basisSeed (some letterSeed))
    (φ : K →+* ℂ) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    StrictLocalBound φ f α := by
  have zero (i) : constantCoeff (R i) = 0 := by
    rw [constantCoeff_eq]
    by_contra n
    simpa using (cost i 0 (mem_support_iff.mpr n)).1
  let a := family hs R zero f norm eq
  have w (e : Expn S) (he : operatorSupport a (index S e)) (_ : 1 < index S e) :
      ∃ k : ℕ, k ≤ e p ∧ index S e ≤ L^k := by
    obtain ⟨i,l,B,m,h,b,j⟩ := he
    obtain rfl : e = m := indexInj hs j
    apply words (R i) p L (cost i) B _ e b
    change B * ((∏ j, den R j : MvPolynomial S K) : RowRing S) = (other R i : RowRing S) at h
    have pe : ∏ j, den R j = den R i * other R i :=
      (Finset.mul_prod_erase _ _ (mem_univ i)).symm
    rw [pe] at h
    have unit : IsUnit (other R i : RowRing S) := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff,← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        coeff_coe,← MvPolynomial.constantCoeff_eq]
      simp [other,den,map_prod,zero]
    apply unit.mul_left_inj.mp
    rw [one_mul,mul_assoc]
    have d : (den R i : RowRing S) = 1-(R i : RowRing S) := by
      change MvPolynomial.coeToMvPowerSeries.ringHom (1-R i) = _
      rw [map_sub,map_one];rfl
    rw [← d]
    simpa using h
  obtain ⟨s,h⟩ := II212.single a p L hp hl w φ nz lt
  obtain ⟨E,field,contains⟩ := I4Contacto.commonField s
  exact h E contains 1 (Or.inr rfl) (Extension.complex φ E)
theorem strictFromWords [ExternalInput.Evertse] {α : K} (hs : PrimeSet S) (R : I → MvPolynomial S K)
    (q : ℕ) (p : S) (hp : p.val ∣ q)
    (letters : ∀ i, ∀ a ∈ (R i).support, q ∣ index S a)
    (f : I → Series) (norm : ∀ i, PowerSeries.constantCoeff (f i) = 0)
    (eq : ∀ i, f i = basisSeed (some letterSeed) + applyOp S (R i) (f i))
    (φ : K →+* ℂ) (nz : α ≠ 0) (lt : ‖φ α‖ < 1) :
    StrictLocalBound φ f α := by
  let L := max p.val (univ.sup fun i => (R i).support.sup (index S))
  apply strict hs R p L (hs _ p.property).one_lt (le_max_left _ _) _ f norm _ φ nz lt
  · intro i a ha
    refine ⟨?_,le_trans ?_ (le_max_right _ _)⟩
    · rw [← indexFactor hs]
      exact (hs _ p.property).factorization_pos_of_dvd (indexPos hs a).ne' (hp.trans (letters i a ha))
    · exact le_trans (Finset.le_sup (f := index S) ha)
        (Finset.le_sup (f := fun i => (R i).support.sup (index S)) (mem_univ i))
  · intro i
    rw [den,opSub,opOne]
    exact sub_eq_iff_eq_add.mpr (eq i)

end II221
