import Exact.SeriesDescent

/-! The empty alphabet and the private descent without a fixed block.
Each rotated equation is assembled directly from the monomials of a
test polynomial. No independence of the evaluated products is assumed. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset
open scoped Classical
variable {I : Type} [Fintype I] {h d p k r : ℕ}

theorem testExpansion (f : I → Series) (P : Form I) :
    aeval (assign PowerSeries.X f) P =
    ∑ a ∈ P.support, P.coeff a • (PowerSeries.X ^ a none * powers f (fun i => a (some i))) := by
  conv => lhs; rw [P.as_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_option,Algebra.smul_def]
  rfl

theorem scalarTest (f : I → Series) {P : Form I} (ne : P ≠ 0) (deg : Degrees h d P)
    (scalar : ∀ a ∈ P.support, ∀ i, a (some i) = 0) :
    ∃ n ≤ h, PowerSeries.coeff n (aeval (assign PowerSeries.X f) P) ≠ 0 := by
  obtain ⟨a,ha⟩ := MvPolynomial.support_nonempty.mpr ne
  refine ⟨a none,(deg a ha).1,?_⟩
  rw [testExpansion,map_sum,sum_eq_single_of_mem a ha]
  · simpa [powers,scalar a ha,PowerSeries.coeff_X_pow] using mem_support_iff.mp ha
  intro b hb e
  have v : a none ≠ b none := by
    intro eq
    apply e
    ext i
    cases i with
    | none => exact eq.symm
    | some j => rw [scalar a ha,scalar b hb]
  simp [powers,scalar b hb,PowerSeries.coeff_X_pow,v]

theorem emptyContact [IsEmpty I] (f : I → Series) : contactList f := by
  intro d
  refine ⟨1,?_⟩
  intro h P ne deg
  obtain ⟨n,t,c⟩ := scalarTest f ne deg (fun _ _ i => isEmptyElim i)
  exact ⟨n,by omega,c⟩

theorem emptySolution {f : Series} (hf : SolutionOn ∅ f) : f ∈ rational := by
  obtain ⟨_,_,P,ne,hr⟩ := hf
  have e : P = C (P.coeff 0) := by
    ext a
    have u : a = 0 := by
      ext i
      exact False.elim (notMem_empty i.val i.property)
    simp [u]
  have nz : P.coeff 0 ≠ 0 := fun h => ne (by simpa [h] using e)
  have t : applyOp ∅ P f ∈ rational := by
    obtain ⟨_,N,D,b,_⟩ := hr
    exact ⟨N,D,b⟩
  rw [e,opC] at t
  simpa [inv_smul_smul₀ nz] using rational.smul_mem (P.coeff 0)⁻¹ t

theorem emptyAlphabetContact : OrderOfContact ∅ := by
  intro ι _ f hf li
  let : IsEmpty ι := ⟨fun i => li.ne_zero i
    ((Submodule.Quotient.mk_eq_zero rational).mpr (emptySolution (hf i)))⟩
  have eq : formalInputs f (fun _ => 0) = assign PowerSeries.X f := by
    funext j;cases j <;> simp [formalInputs,assign]
  rw [eq]
  exact emptyContact f

abbrev MobileExp (r : ℕ) := Option (Fin (r+1)) →₀ ℕ

def blockExp (j : Fin (k+1)) (a : MobileExp r) (u : Blocks (k+1) r) :=
  if u.1 = j then a (some u.2) else 0

def bare (c : K) (m : ℕ) : Form Empty := C c * X none ^ m

theorem bareEval (c : K) (m : ℕ) :
    aeval (assign PowerSeries.X (fun _ : Empty => (0:Series))) (bare c m) =
      c • (PowerSeries.X ^ m : Series) := by
  rw [bare,map_mul,map_pow,aeval_C,aeval_X,Algebra.smul_def]; rfl

def blockCoeff (P : Form (Fin (r+1))) (j : Fin (k+1)) (g : Rot p)
    (v : Blocks (k+1) r → ℕ) :=
  ∑ a ∈ P.support with blockExp j a = v, bare (P.coeff a * (rootVal p g)^a none) (a none)

theorem blockCoeffNonzero {P : Form (Fin (r+1))} {a : MobileExp r}
    (ha : a ∈ P.support) (j : Fin (k+1)) (g : Rot p) :
    blockCoeff P j g (blockExp j a) ≠ 0 := by
  intro e
  have t := congrArg (fun Q => PowerSeries.coeff (a none)
    (aeval (assign PowerSeries.X (fun _ : Empty => (0:Series))) Q)) e
  simp only [blockCoeff,map_sum,bareEval,map_zero] at t
  rw [sum_eq_single a] at t
  · have nz : rootVal p g ≠ 0 := g.val.ne_zero
    simp [PowerSeries.coeff_X_pow,mem_support_iff.mp ha,nz] at t
  swap; · simp [ha]
  intro b hb e
  have ne : a none ≠ b none := by
    intro eq
    apply e
    ext i
    cases i with
    | none => exact eq.symm
    | some i =>
      simpa [blockExp] using congrFun (mem_filter.mp hb).2 (j,i)
  simp [PowerSeries.coeff_X_pow,ne]

theorem powersBlock (f : Fin (r+1) → Series) (g : Fin (k+1) → Rot p)
    (a : MobileExp r) (j : Fin (k+1)) :
    powers (privateRows g f) (blockExp j a) =
      rotate (g j) (powers f (fun i => a (some i))) := by
  rw [powers,Fintype.prod_prod_type,prod_eq_single j]
  · change _ = PowerSeries.rescale _ (∏ i, f i ^ a (some i))
    simp [blockExp,map_prod,privateRows,rotate]
  · intro l _ ne; simp [blockExp,ne]
  · simp

theorem blockSum (f : Fin (r+1) → Series) (g : Fin (k+1) → Rot p)
    (P : Form (Fin (r+1))) (j : Fin (k+1)) :
    (∑ v ∈ P.support.image (blockExp j),
      aeval (assign PowerSeries.X (fun _ : Empty => (0:Series))) (blockCoeff P j (g j) v) *
        powers (privateRows g f) v) = rotate (g j) (aeval (assign PowerSeries.X f) P) := by
  rw [testExpansion,map_sum]
  let F (a : MobileExp r) := rotate (g j)
    (P.coeff a • (PowerSeries.X ^ a none * powers f (fun i => a (some i))))
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (fun a ha => mem_image_of_mem (blockExp j) ha) F)
  apply sum_congr rfl
  intro v _
  rw [blockCoeff,map_sum,sum_mul]
  apply sum_congr rfl
  intro a ha
  unfold F
  rw [← (mem_filter.mp ha).2,powersBlock,bareEval,map_smul]
  change _ = _ • PowerSeries.rescale (rootVal p (g j)) (_ * _)
  rw [map_mul,map_pow,PowerSeries.rescale_X,mul_pow]
  simp only [PowerSeries.smul_eq_C_mul,map_mul,map_pow,mul_assoc]
  rfl

theorem blockSystem (f : Fin (r+1) → Series) (g : Fin (k+1) → Rot p)
    {P : Form (Fin (r+1))} (deg : Degrees h d P)
    (active : ∃ a ∈ P.support, ∃ i, a (some i) ≠ 0) {n : ℕ}
    (high : ∀ i < n, PowerSeries.coeff i (aeval (assign PowerSeries.X f) P) = 0) :
    privateSystem (precision n) PowerSeries.X (fun _ : Empty => 0) (privateRows g f) h d := by
  intro j
  let π := Ideal.Quotient.mkₐ K (precision n)
  refine ⟨P.support.image (blockExp j),blockCoeff P j (g j),?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨a,ha,i,hi⟩ := active
    exact ⟨_,mem_image_of_mem (blockExp j) ha,
      fun e => hi (by simpa [blockExp] using congrFun e (j,i))⟩
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact blockCoeffNonzero ha _ _
  · intro v _
    apply degreesSum
    intro a ha
    have le := (deg a (mem_filter.mp ha).1).1
    exact degreesRaise (degreesMul (degreesConst (h:=0) (d:=0) _)
      (degreesPow degreesZ (a none))) (by simpa) (by simp)
  · intro v hv u
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    have b := (deg a ha).2
    rw [Finsupp.degree_eq_sum,Fintype.sum_option] at b
    have := single_le_sum (f:=fun i => a (some i)) (fun _ _ => Nat.zero_le _) (mem_univ u.2)
    unfold blockExp
    split <;> omega
  · intro v hv u ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact if_neg ne
  · have e : π (rotate (g j) (aeval (assign PowerSeries.X f) P)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mem_span_singleton.mpr
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      change PowerSeries.coeff i (PowerSeries.rescale _ _) = 0
      rw [PowerSeries.coeff_rescale,high i hi,mul_zero]
    rw [← blockSum,map_sum] at e
    simp only [map_mul,assignMap,powers,map_prod,map_pow] at e
    exact e

theorem mobileContact {S : Alphabet} (hp : p.Prime) (hs : PrimeSet S)
    (ord : OrderOfContact (S.erase p)) {f : Fin (r+1) → Series}
    (hf : ∀ i, SolutionOn S (f i)) (li : LinearIndependent K (mobile p ∘ f)) :
    contactList f := by
  obtain ⟨g,_,step⟩ := rotatedDescent hp hs (k:=r+1) (by simp) ord
    (emptyContact (fun _ : Empty => 0)) hf li
  intro d
  obtain ⟨C,c⟩ := step d
  refine ⟨C+1,?_⟩
  intro h P ne deg
  by_cases a : ∀ v ∈ P.support, ∀ i, v (some i) = 0
  · obtain ⟨n,t,u⟩ := scalarTest f ne deg a
    exact ⟨n,by nlinarith,u⟩
  push Not at a
  by_contra! e
  have b := c h ((C+1)*(h+1)+1) (blockSystem f g deg a (fun i hi => e i (by omega)))
  nlinarith
end ArticleI
