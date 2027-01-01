import ArticleOne.I4ContactoUniversal
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]

lemma factorDegree (x : S) (F P : MvPolynomial S K) (nf : F ≠ 0) :
    degreeOf x P ≤ degreeOf x (F*P) := by
  by_cases z : P = 0
  · simp [z]
  rw [← splitDeg,← splitDeg,map_mul,Polynomial.natDegree_mul
    ((map_ne_zero_iff _ (splitX x K).injective).mpr nf)
    ((map_ne_zero_iff _ (splitX x K).injective).mpr z)]
  omega
def reducedAt (x : S) (W : WeightFn S) (D N : MvPolynomial S K) : Prop :=
  ∃ (V P Q : MvPolynomial S K) (v : Expn S),
    D = (1-X x*V)*P ∧ N = (1-X x*V)*Q ∧
    peak W P 0 ∧ peak W P v ∧ 0 < v x ∧ (∀ i, peak W P i → i x ≤ v x) ∧
    Polynomial.resultant (splitX x K P) (splitX x K Q) ≠ 0

theorem uniformCertificates (x : S) (W : WeightFn S) (U : MvPolynomial S K)
    (N : ι → L → MvPolynomial S K) :
    ∃ H, ∀ (w : ι → K) (a : L),
      reducedAt x W (1-X x*U) (∑ i, w i • N i a) →
      RayCertificate x W H (1-X x*U) (∑ i, w i • N i a) := by
  let D := 1-X x*U
  let m := fun j => degreeOf j D + univ.sup (fun i => univ.sup (fun l => degreeOf j (N i l)))
  let t := Iic (Finsupp.equivFunOnFinite.symm m)
  obtain ⟨H,bez⟩ := boundedBezout x t
  refine ⟨m x + H,?_⟩
  rintro w a ⟨V,P,Q,v,d,e,o,r,pv,right,nz⟩
  have nf : (1-X x*V : MvPolynomial S K) ≠ 0 := by
    intro h
    have := congrArg MvPolynomial.constantCoeff h
    simp at this
  have bp (j) : degreeOf j P ≤ m j := by
    have h := factorDegree j _ P nf
    rw [← d] at h
    exact h.trans (Nat.le_add_right _ _)
  have bq (j) : degreeOf j Q ≤ m j := by
    have h := factorDegree j _ Q nf
    rw [← e] at h
    refine h.trans ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_))
    have l : degreeOf j (w i • N i a) ≤ degreeOf j (N i a) :=
      degreeOf_le_iff.mpr fun _ hb => monomial_le_degreeOf _ (support_smul hb)
    exact l.trans ((le_sup (f := fun b => degreeOf j (N i b)) (mem_univ a)).trans
      ((le_sup (f := fun k => univ.sup (fun b => degreeOf j (N k b))) (mem_univ i)).trans
        (Nat.le_add_left _ _)))
  have sub (A : MvPolynomial S K) (h : ∀ j, degreeOf j A ≤ m j) : A.support ⊆ t := by
    intro b hb
    apply mem_Iic.mpr
    intro j
    exact (monomial_le_degreeOf j hb).trans (h j)
  have le := monomial_le_degreeOf x r.1
  obtain ⟨A,C,R,nr,f,b,ha,hc⟩ := bez P Q (sub P bp) (sub Q bq) (pv.trans_le le) nz
  exact ⟨V,P,Q,A,C,R,v,d,e,o,r,pv,right,nr,f,b,Nat.add_le_add (le.trans (bp x)) (hc x),
    Nat.add_le_add (le.trans (bp x)) (ha x),fun j => (ha j).trans (Nat.le_add_left _ _)⟩
