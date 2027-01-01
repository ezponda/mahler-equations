import Exact.LinearOrder

/-! The singleton case of the fixed-space estimate, with the original
scalar hypotheses. The right side needs no bound on conductor primes. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
open scoped Classical
variable {p : ℕ} {f : Series}

def singlePrime (p : ℕ) : ↥({p} : Alphabet) := ⟨p,mem_singleton_self _⟩

theorem singleIndex (a : ↥({p} : Alphabet) →₀ ℕ) : index {p} a = p ^ a (singlePrime p) := by
  rw [index,prod_eq_single (singlePrime p)]
  · rfl
  · intro j _ ne
    exact False.elim (ne (Subtype.ext (mem_singleton.mp j.property)))
  · exact fun h => False.elim (h (mem_univ _))

theorem singleIndexPos {a : ↥({p} : Alphabet) →₀ ℕ} (e : a ≠ 0) :
    0 < a (singlePrime p) := by
  by_contra! h
  apply e
  apply Finsupp.ext
  intro i
  have t : i = singlePrime p := Subtype.ext (mem_singleton.mp i.property)
  rw [t,Finsupp.zero_apply]
  omega

theorem onePrimeSystem (hp : p.Prime) (sol : SolutionOn {p} f) : inSystem p f := by
  obtain ⟨a⟩ := preparePrefix sol
  let P := a.Q
  let m := P.support.sup (fun u => u (singlePrime p))
  let L : Set Series := insert 1 ((fun i => V (p^i) f) '' Set.Iic m)
  have incl (i : ℕ) (hi : i ≤ m) : V (p^i) f ∈ L := Or.inr ⟨i,hi,rfl⟩
  have one : (1:Series) ∈ V p '' L := ⟨1,Or.inl rfl,by rw [Vexpand hp.ne_zero,map_one]⟩
  have more (i : ℕ) (hi : i ≤ m) : V (p^(i+1)) f ∈ V p '' L :=
    ⟨_,incl i hi,by rw [Vcompose hp.ne_zero (pow_ne_zero _ hp.ne_zero),pow_succ']⟩
  obtain ⟨_,N,D,⟨h0,eq⟩,_⟩ := a.rhs
  have dn : (D : Series) ≠ 0 := by
    rw [Ne,Polynomial.coe_eq_zero_iff];intro t;simp [t] at h0
  let W := shifts (D.natDegree+N.natDegree) (V p '' L)
  have closed (x) (hx : x ∈ V p '' L) : (D:Series)*x ∈ W :=
    polyScale D (shiftBase N.natDegree hx)
  have num : (N:Series) ∈ W := by
    have := polyScale N (shiftBase D.natDegree one)
    rwa [mul_one,add_comm N.natDegree] at this
  have zero : P.coeff 0 ≠ 0 := by rw [← MvPolynomial.constantCoeff_eq]; exact a.unit
  have first : (D:Series)*f ∈ W := by
    have tail : (D:Series)*(∑ u ∈ P.support.erase 0, P.coeff u • V (index {p} u) f) ∈ W := by
      rw [Finset.mul_sum]
      apply Submodule.sum_mem
      intro u hu
      obtain ⟨ne,t⟩ := mem_erase.mp hu
      rw [mul_smul_comm,singleIndex]
      apply W.smul_mem
      apply closed
      have lo := singleIndexPos ne
      have hi : u (singlePrime p) ≤ m := le_sup (f:=fun a => a (singlePrime p)) t
      obtain ⟨i,hi'⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
      rw [hi']
      exact more _ (by omega)
    change (D:Series) * applyOp {p} P f = (N:Series) at eq
    rw [applyOp,← add_sum_erase _ _ (MvPolynomial.mem_support_iff.mpr zero),
      singleIndex,Finsupp.zero_apply,pow_zero,Vone,mul_add,mul_smul_comm] at eq
    have mem : P.coeff 0 • ((D:Series)*f) ∈ W := (eq_sub_of_add_eq eq).symm ▸ W.sub_mem num tail
    simpa [inv_smul_smul₀ zero] using W.smul_mem (P.coeff 0)⁻¹ mem
  refine ⟨L,⟨((Set.finite_Iic m).image _).insert _,D,D.natDegree+N.natDegree,dn,?_⟩,
    by simpa [Vone] using incl 0 (Nat.zero_le _)⟩
  rintro x (e|⟨i,hi,rfl⟩)
  · exact e.symm ▸ closed 1 one
  cases i with
  | zero => simpa [Vone] using first
  | succ i => exact closed _ (more _ (Nat.le_of_succ_le hi))

theorem singletonFixed (hp : p.Prime) : FixedContact {p} p := by
  intro I _ y sol li fix
  exact contactBySections hp fix li (fun i => onePrimeSystem hp (sol i))

theorem singletonOrder (hp : p.Prime) : OrderOfContact {p} := by
  apply orderStep hp (by simpa [PrimeSet]) _ (singletonFixed hp)
  simpa using emptyAlphabetContact

theorem pairOfFixed {q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (first : FixedContact {p,q} p) : OrderOfContact {p,q} :=
  pairOrder hp hq ne first (singletonFixed hq)
end ArticleI
