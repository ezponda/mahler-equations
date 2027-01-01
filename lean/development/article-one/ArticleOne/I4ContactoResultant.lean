import ArticleOne.I4ContactoShort
import Mathlib.RingTheory.Polynomial.Resultant.Basic
open ArticleI MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {R : Type} [CommRing R]

def splitX (x : S) (R : Type) [CommRing R] :=
  (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe x).symm).trans
    (MvPolynomial.optionEquivLeft R {b : S // b ≠ x})
lemma splitMap (x : S) (φ : R →+* K) (P : MvPolynomial S R) :
    splitX x K (map φ P) = Polynomial.map (map φ) (splitX x R P) := by
  let f := (splitX x K).toRingEquiv.toRingHom.comp (MvPolynomial.map φ)
  let g := (Polynomial.mapRingHom (MvPolynomial.map φ)).comp (splitX x R).toRingEquiv.toRingHom
  suffices f = g from DFunLike.congr_fun this P
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [f,g,splitX]
  · intro j
    simp [f,g,splitX]
    split <;> simp

lemma degreeMap (φ : R →+* K) (P : MvPolynomial S R) (j : S) :
    degreeOf j (map φ P) ≤ degreeOf j P :=
  degreeOf_le_iff.mpr fun _ h => monomial_le_degreeOf j (support_map_subset φ P h)

lemma splitDeg (x : S) (P : MvPolynomial S R) :
    (splitX x R P).natDegree = degreeOf x P := (degreeOf_eq_natDegree x P).symm

theorem uniformBezout (x : S) (D N : MvPolynomial S R) (p : 0 < degreeOf x D) :
    ∃ H : ℕ, ∀ φ : R →+* K, degreeOf x (map φ D) = degreeOf x D →
      Polynomial.resultant (splitX x K (map φ D)) (splitX x K (map φ N)) ≠ 0 →
      ∃ A C Q : MvPolynomial S K, Q ≠ 0 ∧ (∀ b ∈ Q.support, b x = 0) ∧
        A*map φ N + C*map φ D = Q ∧
        (∀ j, degreeOf j A ≤ H) ∧ (∀ j, degreeOf j C ≤ H) := by
  let e := splitX x R
  let d := e D
  let n := e N
  obtain ⟨c,a,_,_,eq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant d n le_rfl le_rfl
    (Or.inl (show d.natDegree ≠ 0 by unfold d e; rw [splitDeg]; exact p.ne'))
  let A := e.symm a
  let B := e.symm c
  let Q := e.symm (Polynomial.C (d.resultant n))
  have ident : A*N+B*D = Q := by
    apply e.injective
    simp only [A,B,Q,map_add,map_mul,AlgEquiv.apply_symm_apply]
    rw [add_comm,mul_comm a,mul_comm c]
    exact eq
  have flat : degreeOf x Q = 0 := by
    rw [← splitDeg]
    change (e (e.symm _)).natDegree = 0
    rw [e.apply_symm_apply,Polynomial.natDegree_C]
  refine ⟨A.totalDegree+B.totalDegree,?_⟩
  intro φ same nz
  refine ⟨map φ A,map φ B,map φ Q,?_,?_,by rw [← map_mul,← map_mul,← map_add,ident],
    fun j => (degreeMap φ A j).trans ((degreeOf_le_totalDegree A j).trans (Nat.le_add_right _ _)),
    fun j => (degreeMap φ B j).trans ((degreeOf_le_totalDegree B j).trans (Nat.le_add_left _ _))⟩
  · intro z
    have h := splitMap x φ Q
    rw [z,map_zero] at h
    change 0 = Polynomial.map (map φ) (e (e.symm (Polynomial.C (d.resultant n)))) at h
    rw [e.apply_symm_apply,Polynomial.map_C,← Polynomial.resultant_map_map] at h
    let F := splitX x K (map φ D)
    let G := splitX x K (map φ N)
    have fd : F.natDegree = d.natDegree := by rw [splitDeg,same,splitDeg]
    have gn : G.natDegree ≤ n.natDegree := by rw [splitDeg,splitDeg]; exact degreeMap φ N x
    have h' : F.resultant G d.natDegree n.natDegree = 0 := by
      apply Polynomial.C_injective
      rw [map_zero]
      unfold F G
      rw [splitMap,splitMap]
      exact h.symm
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le gn
    rw [← fd,hk,Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl] at h'
    have nf : F ≠ 0 := by
      intro hf
      have l := splitDeg x D
      change d.natDegree = _ at l
      rw [hf,Polynomial.natDegree_zero] at fd
      omega
    exact (mul_ne_zero (pow_ne_zero k (Polynomial.leadingCoeff_ne_zero.mpr nf)) nz) h'
  · intro b hb
    exact Nat.eq_zero_of_le_zero ((monomial_le_degreeOf x hb).trans ((degreeMap φ Q x).trans_eq flat))
