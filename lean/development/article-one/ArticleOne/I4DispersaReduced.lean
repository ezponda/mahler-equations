import ArticleOne.I4DispersaWidths
import ArticleOne.I4DispersaRows
import ArticleOne.I4DispersaResidue
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI MvPowerSeries
open scoped Classical
variable {S : Alphabet} {k ι R : Type} [Field k] [CommRing R] [Fintype ι] {b : ℕ}

theorem combo_eq (C : ι → MvPowerSeries S k) (lin : (ι → k) →ₗ[k] k) :
    combo C lin = ∑ i, lin (Pi.single i 1) • C i := by
  apply MvPowerSeries.ext
  intro a
  let v : ι → k := fun i => coeff a (C i)
  have e : v = ∑ i, v i • Pi.single i (1:k) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  change lin v = _
  rw [e,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

theorem reducedOfRows (C : ι → MvPowerSeries S k) (D : MvPolynomial S k)
    (hd : D.coeff 0 = 1) (db : Box (D : MvPowerSeries S k) b)
    (num : ∀ i, Box ((D : MvPowerSeries S k)*C i) b)
    (rows : ∀ lin : (ι → k) →ₗ[k] k, lin ≠ 0 → ∃ a : S →₀ ℕ,
      b < size a ∧ lin (fun i => coeff a (C i)) ≠ 0)
    (deg : ∀ i, Bounded (fun a => (size a : ℝ)) b ((D : MvPowerSeries S k)*C i)) :
    Nonempty (Reduced C b) := by
  have vanish (lin : (ι → k) →ₗ[k] k) (a : S →₀ ℕ)
      (z : ∀ i, coeff a ((D : MvPowerSeries S k)*C i) = 0) :
      coeff a ((D : MvPowerSeries S k)*combo C lin) = 0 := by
    rw [combo_eq,mul_sum,map_sum]
    exact sum_eq_zero fun i _ => by rw [mul_smul_comm,map_smul,z,smul_zero]
  refine ⟨⟨D,hd,db,?_,?_⟩⟩
  · intro lin a nz i
    by_contra! h
    exact nz (vanish lin a (fun j => by
      by_contra nonzero
      exact h.not_ge (num j a nonzero i)))
  · intro lin ne
    rintro ⟨G,eq⟩
    obtain ⟨a,ha,hne⟩ := rows lin ne
    have hg : G.coeff a ≠ 0 := by
      rw [← MvPolynomial.coeff_coe,← eq]
      exact hne
    have dn : D ≠ 0 := by intro e; simp [e] at hd
    have gn : G ≠ 0 := by intro e; simp [e] at hg
    have bound : (D*G).totalDegree ≤ b := by
      apply Finset.sup_le
      intro t ht
      have nz := MvPolynomial.mem_support_iff.mp ht
      rw [← MvPolynomial.coeff_coe,MvPolynomial.coe_mul,← eq] at nz
      have le : size t ≤ b := le_of_not_gt fun h => nz (vanish lin t (fun i =>
        deg i t (by change (b : ℝ) < size t; exact_mod_cast h)))
      simpa [size,Finsupp.sum_fintype] using le
    rw [MvPolynomial.totalDegree_mul_of_isDomain dn gn] at bound
    have := polySize G hg
    omega
def sections (m : ℕ) (r : ι → ZMod m) (B : ι → MvPowerSeries S R) :=
  fun i => part (fun a => (index S a : ZMod m)) (r i) (B i)

theorem reduceSections (red : R →+* k) (m period : ℕ)
    (pow : ∀ i : S, (i.val : ZMod m)^period = 1)
    (r : ι → ZMod m) (B : ι → MvPowerSeries S R) (D : MvPolynomial S R)
    (hd : D.coeff 0 = 1) (db : D.totalDegree ≤ b)
    (fixed : ∀ a, D.coeff a ≠ 0 → ∀ i, period ∣ a i)
    (num : ∀ i, ∃ A : MvPolynomial S R, A.totalDegree ≤ b ∧
      (D : MvPowerSeries S R)*B i = A)
    (test : ∀ lin : (ι → k) →ₗ[k] k, lin ≠ 0 → ∃ a : S →₀ ℕ, b < size a ∧
      lin (fun i => red (coeff a (sections m r B i))) ≠ 0) :
    Nonempty (Reduced (fun i => MvPowerSeries.map red (sections m r B i)) b) := by
  let E := MvPolynomial.map red D
  have em : (E : MvPowerSeries S k) = MvPowerSeries.map red (D : MvPowerSeries S R) := by
    ext a
    simp [E,MvPolynomial.coeff_coe,MvPolynomial.coeff_map,coeff_map]
  have coord (A : MvPolynomial S R) (a : S →₀ ℕ) (nz : A.coeff a ≠ 0) (i : S) :
      a i ≤ A.totalDegree :=
    (MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr nz)).trans
      (MvPolynomial.degreeOf_le_totalDegree A i)
  have orig (i : ι) (a : S →₀ ℕ)
      (nz : coeff a ((E : MvPowerSeries S k)*MvPowerSeries.map red (sections m r B i)) ≠ 0) :
      ∃ A : MvPolynomial S R, A.totalDegree ≤ b ∧ A.coeff a ≠ 0 := by
    obtain ⟨A,le,e⟩ := num i
    refine ⟨A,le,?_⟩
    rw [em,← map_mul,coeff_map] at nz
    unfold sections at nz
    rw [residue m period pow _ _ _ (fun t ht => fixed t
      (by rwa [MvPolynomial.coeff_coe] at ht)),e] at nz
    intro z
    apply nz
    change red (if _ then coeff a (A : MvPowerSeries S R) else 0) = 0
    simp [MvPolynomial.coeff_coe,z]
  apply reducedOfRows _ E
  · simp [E,MvPolynomial.coeff_map,hd]
  · intro a ha i
    rw [em,coeff_map,MvPolynomial.coeff_coe] at ha
    exact (coord D a (fun h => ha (by rw [h,map_zero])) i).trans db
  · intro i a ha j
    obtain ⟨A,le,h⟩ := orig i a ha
    exact (coord A a h j).trans le
  · simpa only [coeff_map] using test
  · intro i a ha
    by_contra nz
    obtain ⟨A,le,h⟩ := orig i a nz
    have sz := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
    rw [Finsupp.sum_fintype _ _ (by simp)] at sz
    exact ha.not_ge (by change (size a : ℝ) ≤ b; exact_mod_cast sz.trans le)
end I4Dispersa
