import Exact.FreeBlock

/-! Rotating a mixed polynomial. The contact estimate for the fixed
list ensures that no nonzero coefficient polynomial vanishes identically.
Degree constants are chosen after the rotations and before the test. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {Y : Type} [Fintype Y] {h d p k r : ℕ} {y : Y → Series}

theorem coordBound {P : Form Y} (deg : Degrees h d P)
    {a : Option Y →₀ ℕ} (ha : a ∈ P.support) (i : Y) : a (some i) ≤ d := by
  have b := (deg a ha).2
  rw [Finsupp.degree_eq_sum,Fintype.sum_option] at b
  have := single_le_sum (f:=fun i => a (some i)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

omit [Fintype Y] in
theorem atFixedZ (y : Y → Series) (D : Polynomial K) :
    aeval (assign PowerSeries.X y) (inZ Y D) = (D : Series) := by
  have e : formalInputs y (fun _ => 0) = assign PowerSeries.X y := by
    funext j;cases j <;> simp [formalInputs,assign]
  rw [← e,seriesInZ]

omit [Fintype Y] in
theorem rotatedCoordinate (g : Rot p) (fix : ∀ i, y i ∈ fixedMod p) (i : Y) (d : ℕ) :
    ∃ (m : ℕ) (u : Series) (F : ℕ → Form Y), u ≠ 0 ∧ ∀ l ≤ d, Degrees m d (F l) ∧
      aeval (assign PowerSeries.X y) (F l) = u * rotate g (y i) ^ l := by
  obtain ⟨N,D,h0,eq⟩ := fix i g
  let A := inZ Y D * X (some i) + inZ Y N
  let b := D.natDegree + N.natDegree
  have deg : Degrees b 1 A := degreesAdd
    (degreesRaise (degreesMul (degreesInZ D) (degreesVariable i)) (by unfold b;omega) le_rfl)
    (degreesRaise (degreesInZ N) (by unfold b;omega) (by decide))
  have ev : aeval (assign PowerSeries.X y) A = (D:Series) * rotate g (y i) := by
    rw [show A = _ from rfl,map_add,map_mul,atFixedZ,atFixedZ,aeval_X,assign,← eq,mul_sub]
    ring
  have nz : (D : Series) ≠ 0 := by
    rw [Ne,Polynomial.coe_eq_zero_iff]
    exact fun z => h0 (by rw [z,Polynomial.eval_zero])
  refine ⟨b*d+D.natDegree*d,(D:Series)^d,fun l => A^l * inZ Y D^(d-l),pow_ne_zero _ nz,?_⟩
  intro l le
  refine ⟨degreesRaise (degreesMul (degreesPow deg l) (degreesPow (degreesInZ D) (d-l)))
    (Nat.add_le_add (Nat.mul_le_mul_left _ le) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
    (by simpa),?_⟩
  rw [map_mul,map_pow,map_pow,ev,atFixedZ,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le le]

theorem rotatedCoefficient (g : Rot p) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    (d : ℕ) :
    ∃ (m : ℕ) (u : Series), ∀ h : ℕ, ∀ P : Form Y, P ≠ 0 → Degrees h d P →
      ∃ Q : Form Y, Q ≠ 0 ∧ Degrees (h+m) (Fintype.card Y*d) Q ∧
        aeval (assign PowerSeries.X y) Q = u * rotate g (aeval (assign PowerSeries.X y) P) := by
  choose b U F nz good using fun i => rotatedCoordinate g fix i d
  let m := univ.sup b
  let u := ∏ i, U i
  refine ⟨Fintype.card Y*m,u,?_⟩
  intro h P ne deg
  let T (a : Option Y →₀ ℕ) : Form Y :=
    C (P.coeff a * (rootVal p g)^a none) * X none ^ a none * ∏ i, F i (a (some i))
  have value : aeval (assign PowerSeries.X y) (∑ a ∈ P.support, T a) =
      u * rotate g (aeval (assign PowerSeries.X y) P) := by
    rw [map_sum,testExpansion,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro a ha
    unfold T
    rw [map_mul,map_mul,aeval_C,map_pow,aeval_X,assign,map_prod,map_smul]
    simp only [fun i => (good i _ (coordBound deg ha i)).2,prod_mul_distrib]
    change PowerSeries.C _ * _ * _ = u * (_ • PowerSeries.rescale (rootVal p g) (_ * _))
    simp only [powers,PowerSeries.smul_eq_C_mul,map_mul,map_pow,rotate,map_prod,PowerSeries.rescale_X,mul_pow,LinearMap.coe_mk,AddHom.coe_mk]
    unfold u
    ring
  refine ⟨_,?_,?_,value⟩
  · intro z
    have hu : u ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => nz i)
    rw [z,map_zero,eq_comm] at value
    have v := congrArg (rotate g⁻¹) ((mul_eq_zero.mp value).resolve_left hu)
    rw [← rotateMul,inv_mul_cancel,rotateOne,map_zero] at v
    obtain ⟨_,e⟩ := hy d
    obtain ⟨n,_,c⟩ := e h P ne deg
    exact c (by rw [v,map_zero])
  · apply degreesSum
    intro a ha
    have bd : Degrees h 0 (C (P.coeff a * (rootVal p g)^a none) * X none ^ a none : Form Y) :=
      degreesRaise (degreesMul (degreesConst (h:=0) (d:=0) _) (degreesPow degreesZ _))
        (by simpa using (deg a ha).1) (by simp)
    have t := degreeProd univ (fun i => F i (a (some i))) (fun i =>
      degreesRaise (good i _ (coordBound deg ha i)).1 (show b i ≤ m from le_sup (mem_univ _)) le_rfl)
    simpa [T] using degreesMul bd t

abbrev MixedExp (Y : Type) (r : ℕ) := Option (Y ⊕ Fin (r+1)) →₀ ℕ

def fixedExp (a : MixedExp Y r) : Option Y →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => a (i.map Sum.inl))

def privateExp (a : MixedExp Y r) : MobileExp r :=
  Finsupp.equivFunOnFinite.symm (fun i => a (i.map Sum.inr))

def fibrePoly (P : Form (Y ⊕ Fin (r+1))) (j : Fin (k+1)) (v : Blocks (k+1) r → ℕ) :=
  ∑ a ∈ P.support with blockExp j (privateExp a) = v, monomial (fixedExp a) (P.coeff a)

theorem fibreNonzero {P : Form (Y ⊕ Fin (r+1))} {a : MixedExp Y r}
    (ha : a ∈ P.support) (j : Fin (k+1)) :
    fibrePoly P j (blockExp j (privateExp a)) ≠ 0 := by
  intro e
  have t := congrArg (fun Q => AddMonoidAlgebra.coeff Q (fixedExp a)) e
  rw [fibrePoly,coeff_sum,MvPolynomial.coeff_zero, Finsupp.zero_apply,sum_eq_single a] at t
  · exact mem_support_iff.mp ha (by simpa using t)
  · intro b hb e
    rw [coeff_monomial,if_neg]
    intro h
    apply e
    ext i
    cases i with
    | none => exact DFunLike.congr_fun h none
    | some i =>
      cases i with
      | inl l => exact DFunLike.congr_fun h (some l)
      | inr l => simpa [blockExp,privateExp] using congrFun (mem_filter.mp hb).2 (j,l)
  · simp [ha]

theorem fibreDegrees {P : Form (Y ⊕ Fin (r+1))} (deg : Degrees h d P)
    (j : Fin (k+1)) (v : Blocks (k+1) r → ℕ) :
    Degrees h d (fibrePoly P j v) := by
  apply degreesSum
  intro a ha i hi
  have e : fixedExp a = i := by
    by_contra v
    exact mem_support_iff.mp hi (by simp [coeff_monomial,v])
  subst i
  obtain ⟨le,t⟩ := deg a (mem_filter.mp ha).1
  refine ⟨le,?_⟩
  rw [Finsupp.degree_eq_sum,Fintype.sum_option,Fintype.sum_sum_type] at t
  rw [Finsupp.degree_eq_sum,Fintype.sum_option]
  change a none + (∑ i : Y, a (some (.inl i))) ≤ d + a none
  omega

theorem fibreSum (y : Y → Series) (f : Fin (r+1) → Series)
    (P : Form (Y ⊕ Fin (r+1))) (j : Fin (k+1)) :
    (∑ v ∈ P.support.image (blockExp j ∘ privateExp),
      aeval (assign PowerSeries.X y) (fibrePoly P j v) *
        powers f (fun i => v (j,i))) =
      aeval (assign PowerSeries.X (Sum.elim y f)) P := by
  rw [testExpansion]
  let F (a : MixedExp Y r) := P.coeff a • (PowerSeries.X ^ a none *
    powers (Sum.elim y f) (fun i => a (some i)))
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to
    (fun a ha => mem_image_of_mem (blockExp j ∘ privateExp) ha) F)
  apply sum_congr rfl
  intro v _
  rw [fibrePoly,map_sum,sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [← (mem_filter.mp ha).2,aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_option]
  simp [F,Algebra.smul_def,powers,Fintype.prod_sum_type,blockExp,fixedExp,privateExp,assign,mul_assoc]

theorem mixedSystem (g : Fin (k+1) → Rot p) (fix : ∀ i, y i ∈ fixedMod p)
    (hy : contactList y) (f : Fin (r+1) → Series) (d : ℕ) :
    ∃ m : ℕ, ∀ h n : ℕ, ∀ P : Form (Y ⊕ Fin (r+1)), Degrees h d P →
    (∃ a ∈ P.support, ∃ i, a (some (.inr i)) ≠ 0) →
    (∀ i < n, PowerSeries.coeff i (aeval (assign PowerSeries.X (Sum.elim y f)) P) = 0) →
    privateSystem (precision n) PowerSeries.X y (privateRows g f) (h+m) (Fintype.card Y*d+d) := by
  choose b U step using fun j => rotatedCoefficient (g j) fix hy d
  refine ⟨univ.sup b,?_⟩
  intro h n P deg active high j
  let t := P.support.image (blockExp j ∘ privateExp)
  have ex (v : Blocks (k+1) r → ℕ) (hv : v ∈ t) := step j h (fibrePoly P j v)
    (by obtain ⟨a,ha,rfl⟩ := mem_image.mp hv;exact fibreNonzero ha j) (fibreDegrees deg j v)
  choose! Q nz bound val using ex
  let π := Ideal.Quotient.mkₐ K (precision n)
  refine ⟨t,Q,?_,nz,?_,?_,?_,?_⟩
  · obtain ⟨a,ha,i,hi⟩ := active
    exact ⟨_,mem_image_of_mem (blockExp j ∘ privateExp) ha,
      fun e => hi (by simpa [blockExp,privateExp] using congrFun e (j,i))⟩
  · intro v hv
    exact degreesRaise (bound v hv) (Nat.add_le_add_left (le_sup (mem_univ j)) _) (by omega)
  · intro v hv u
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    change (if u.1 = j then a (some (.inr u.2)) else 0) ≤ _
    have := coordBound deg ha (.inr u.2)
    split <;> omega
  · intro v hv u ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact if_neg ne
  · have eq : (∑ v ∈ t, aeval (assign PowerSeries.X y) (Q v) * powers (privateRows g f) v) =
        U j * rotate (g j) (aeval (assign PowerSeries.X (Sum.elim y f)) P) := by
      rw [← fibreSum y f P j,map_sum,Finset.mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [val v hv]
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      rw [Function.comp_apply,powersBlock,mul_assoc]
      have e : (fun i => blockExp j (privateExp a) (j,i)) = fun i => privateExp a (some i) := by
        funext i; simp [blockExp]
      rw [e]
      exact congrArg (U j * ·) (map_mul (PowerSeries.rescale (rootVal p (g j))) _ _).symm
    have e : π (U j * rotate (g j) (aeval (assign PowerSeries.X (Sum.elim y f)) P)) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply Ideal.mul_mem_left
      apply Ideal.mem_span_singleton.mpr
      apply PowerSeries.X_pow_dvd_iff.mpr
      intro i hi
      change PowerSeries.coeff i (PowerSeries.rescale _ _) = 0
      rw [PowerSeries.coeff_rescale,high i hi,mul_zero]
    rw [← eq,map_sum] at e
    simp only [map_mul,assignMap,powers,map_prod,map_pow] at e
    exact e

theorem mixedContact {S : Alphabet} (hp : p.Prime) (hs : PrimeSet S)
    (ord : OrderOfContact (S.erase p)) (fix : ∀ i, y i ∈ fixedMod p) (hy : contactList y)
    {f : Fin (r+1) → Series} (hf : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (mobile p ∘ f)) :
    contactList (Sum.elim y f) := by
  obtain ⟨g,_,step⟩ := rotatedDescent hp hs (k:=Fintype.card Y+(r+1)) rfl ord hy hf li
  intro d
  obtain ⟨m,sys⟩ := mixedSystem g fix hy f d
  obtain ⟨C,c⟩ := step (Fintype.card Y*d+d)
  obtain ⟨L,slow⟩ := hy d
  refine ⟨L+C*(m+1),?_⟩
  intro h P ne deg
  by_cases a : ∀ v ∈ P.support, ∀ i, v (some (.inr i)) = 0
  · obtain ⟨v,hv⟩ := MvPolynomial.support_nonempty.mpr ne
    let j : Fin 1 := 0
    have z (u) (hu : u ∈ P.support) : (blockExp j ∘ privateExp) u = 0 := by
      funext i; simp [blockExp,privateExp,a u hu]
    have im : P.support.image (blockExp j ∘ privateExp) = {0} := by
      ext w
      rw [mem_image,mem_singleton]
      exact ⟨by rintro ⟨u,hu,rfl⟩;exact z u hu, by rintro rfl;exact ⟨v,hv,z v hv⟩⟩
    have nz := fibreNonzero hv j
    have zz : blockExp j (privateExp v) = 0 := z v hv
    rw [zz] at nz
    obtain ⟨n,t,u⟩ := slow h _ nz (fibreDegrees deg j 0)
    rw [← fibreSum y f P j,im,sum_singleton,show powers f (fun i => (0 : Blocks 1 r → ℕ) (j,i)) = 1
      by simp [powers],mul_one]
    exact ⟨n,t.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),u⟩
  push Not at a
  by_contra! e
  have b := c (h+m) ((L+C*(m+1))*(h+1)+1) (sys h _ P deg a (fun i hi => e i (by omega)))
  nlinarith [Nat.zero_le (C*m*h)]
end ArticleI
