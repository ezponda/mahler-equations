import ArticleOne.I4BaseLinear
noncomputable section
namespace I4Base
open ArticleI MvPolynomial Finset
open scoped Classical
variable {S : Alphabet}

def Fits (N : S → ℕ) (Q : MvPolynomial S K) :=
  ∀ a ∈ Q.support, ∀ p : S, a p < N p

theorem fits_iff {N : S → ℕ} {Q : MvPolynomial S K} (q : Q ≠ 0) :
    Fits N Q ↔ ∀ p, degreeOf p Q < N p := by
  constructor
  · intro h p
    obtain ⟨a,ha⟩ := support_nonempty.mpr q
    have pos := h a ha p
    have le : degreeOf p Q ≤ N p - 1 :=
      degreeOf_le_iff.mpr fun b hb => Nat.le_sub_one_of_lt (h b hb p)
    omega
  · intro h a ha p
    exact (monomial_le_degreeOf p ha).trans_lt (h p)

theorem erosion (N : S → ℕ) {D : MvPolynomial S K} (d : D ≠ 0)
    (Q : MvPolynomial S K) :
    Fits N (D * Q) ↔ Fits (fun p => N p - degreeOf p D) Q := by
  by_cases q : Q = 0
  · simp [q,Fits]
  rw [fits_iff (mul_ne_zero d q),fits_iff q]
  apply forall_congr'
  intro p
  rw [degreeOf_mul_eq d q]
  omega

theorem pascalDegree {w : S → K} (nz : ∀ p, w p ≠ 0) (p : S) :
    degreeOf p (den S w) = 1 := by
  have h : Finsupp.single p 1 ∈ (den S w).support := by
    rw [mem_support_iff,readW]
    exact neg_ne_zero.mpr (nz p)
  apply le_antisymm
  · rw [← linearDegree (show w ≠ 0 from fun e => nz p (congrFun e p))]
    exact degreeOf_le_totalDegree _ _
  · simpa using monomial_le_degreeOf p h

theorem firstTerm {D Q : MvPolynomial S K} (d : constantCoeff D = 1) (q : Q ≠ 0) :
    ∃ a ∈ Q.support, a ∈ (D * Q).support := by
  obtain ⟨a,ha,low⟩ := exists_min_image Q.support (fun b => ∑ p : S, b p) (support_nonempty.mpr q)
  refine ⟨a,ha,?_⟩
  rw [mem_support_iff,coeff_mul,Finset.sum_eq_single_of_mem (0,a) (by simp)]
  · simpa [← constantCoeff_eq,d] using mem_support_iff.mp ha
  · rintro ⟨b,c⟩ h ne
    have e : b+c = a := mem_antidiagonal.mp h
    change D.coeff b * Q.coeff c = 0
    by_cases hc : c ∈ Q.support
    · have l := low c hc
      have eq : ∑ p : S, a p = (∑ p : S, b p) + ∑ p : S, c p := by
        simp [← e,Finset.sum_add_distrib]
      have z : b = 0 := by
        ext p
        have le := single_le_sum (f := fun i : S => b i) (fun _ _ => Nat.zero_le _) (mem_univ p)
        change b p = 0
        omega
      exact (ne (by simp_all)).elim
    · rw [notMem_support_iff.mp hc,mul_zero]

theorem boundaryFree {N : S → ℕ} {w : S → K} (nz : ∀ p, w p ≠ 0)
    {P : MvPolynomial S K} (box : Fits N P)
    (edge : ∀ a ∈ P.support, ∃ p, a p + 1 = N p)
    (dvd : den S w ∣ P) : P = 0 := by
  obtain ⟨Q,rfl⟩ := dvd
  by_cases q : Q = 0
  · simp [q]
  have d : den S w ≠ 0 := fun h => by simpa [h] using origin w
  have small := (erosion N d Q).mp box
  obtain ⟨a,h,k⟩ := firstTerm (origin w) q
  obtain ⟨p,e⟩ := edge a k
  have l := small a h p
  dsimp only at l
  rw [pascalDegree nz] at l
  omega

/-- U is the space on retained columns, W the omitted columns and J the row indices. -/
theorem omittedColumns {U W J V : Type} [AddCommGroup V] [Module K V]
    [Fintype U] [Fintype W] [Fintype J]
    (L : ((U → K) × (W → K)) →ₗ[K] V)
    (R : (J → K) →ₗ[K] ((U → K) × (W → K)))
    (inj : Function.Injective R) (rows : LinearMap.range R = LinearMap.ker L) :
    let H := (LinearMap.snd K (U → K) (W → K)).comp R
    let A := L.comp (LinearMap.inl K (U → K) (W → K))
    Module.finrank K (LinearMap.range A) + Fintype.card J =
      Fintype.card U + Module.finrank K (LinearMap.range H) := by
  intro H A
  let F := ((LinearMap.fst K (U → K) (W → K)).comp R).comp (LinearMap.ker H).subtype
  have z (x : LinearMap.ker H) : (R x.val).2 = 0 := x.property
  have fi : Function.Injective F := by
    intro x y e
    exact Subtype.ext (inj (Prod.ext e ((z x).trans (z y).symm)))
  have ra : LinearMap.range F = LinearMap.ker A := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change L ((R y.val).1,0) = 0
      rw [← z y,Prod.mk.eta]
      exact LinearMap.mem_ker.mp (rows ▸ (LinearMap.mem_range_self R y.val))
    · intro h
      have m : (x,0) ∈ LinearMap.range R := by
        rw [rows]
        exact h
      obtain ⟨y,e⟩ := m
      exact ⟨⟨y,show (R y).2 = 0 from congrArg Prod.snd e⟩,congrArg Prod.fst e⟩
  have a := A.finrank_range_add_finrank_ker
  have b := H.finrank_range_add_finrank_ker
  rw [← ra,LinearMap.finrank_range_of_inj fi,Module.finrank_pi] at a
  rw [Module.finrank_pi] at b
  omega
end I4Base
