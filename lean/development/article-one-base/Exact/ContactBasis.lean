import Exact.MixedBlock

/-! Transporting contact through a spanning list, then separating
fixed residuals from a basis of the moving classes. -/
noncomputable section
namespace ArticleI
open MvPolynomial Finset Submodule
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {f : I → Series} {v : J → Series}
variable {p : ℕ} {S : Alphabet}

omit [Fintype I] in
theorem recoverVariables (li : LinearIndependent K f) :
    ∃ B : Series →ₗ[K] Form I, ∀ i, B (f i) = X (some i) := by
  let b := Module.Basis.span li
  let L := b.constr K (fun i => (X (some i) : Form I))
  obtain ⟨B,e⟩ := L.exists_extend
  refine ⟨B,fun i => ?_⟩
  have t := DFunLike.congr_fun e (b i)
  rw [LinearMap.comp_apply,show L (b i) = _ from Module.Basis.constr_basis b K _ i] at t
  simpa [b] using t

theorem linearSubstitution (c : I → J → K) {h d : ℕ} {P : Form I} (deg : Degrees h d P) :
    Degrees h (Fintype.card I*d) (aeval (assign (X none)
      (fun i => ∑ j, c i j • (X (some j) : Form J))) P) := by
  let L (i : I) := ∑ j, c i j • (X (some j) : Form J)
  have bd (i : I) : Degrees 0 1 (L i) := by
    apply degreesSum
    intro j _
    rw [Algebra.smul_def]
    exact degreesMul (degreesConst (h:=0) (d:=0) _) (degreesVariable j)
  rw [P.as_sum,map_sum]
  apply degreesSum
  intro a ha
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_option,← mul_assoc]
  have z : Degrees h 0 (C (P.coeff a) * X none ^ a none : Form J) :=
    degreesRaise (degreesMul (degreesConst (h:=0) (d:=0) _) (degreesPow degreesZ _))
      (by simpa using (deg a ha).1) (by simp)
  have t := degreeProd univ (fun i => L i ^ a (some i)) (fun i =>
    degreesRaise (degreesPow (bd i) _) (show 0*a (some i) ≤ 0 by simp)
      (show 1*a (some i) ≤ d by simpa using coordBound deg ha i))
  simpa [L,assign] using degreesMul z t

theorem contactSpan (li : LinearIndependent K f) (good : contactList v)
    (mem : ∀ i, f i ∈ span K (Set.range v)) : contactList f := by
  choose c hc using fun i => (mem_span_range_iff_exists_fun K).mp (mem i)
  obtain ⟨B,b⟩ := recoverVariables li
  let T := aeval (assign (X none) (fun i => ∑ j, c i j • (X (some j) : Form J))) (R:=K)
  have e : (aeval (assign (X none) (B ∘ v))).comp T = AlgHom.id K (Form I) := by
    apply algHom_ext
    rintro (_|i)
    · simp [T,assign]
    · simp only [T,AlgHom.comp_apply,aeval_X,assign,map_sum,map_smul,Function.comp_apply,
        AlgHom.id_apply]
      rw [← b,← hc i,map_sum];simp only [map_smul]
  have a : (aeval (assign PowerSeries.X v)).comp T = aeval (assign PowerSeries.X f) := by
    apply algHom_ext
    rintro (_|i)
    · simp [T,assign]
    · simpa [T,assign] using hc i
  intro d
  obtain ⟨C,step⟩ := good (Fintype.card I*d)
  refine ⟨C,?_⟩
  intro h P ne deg
  have nz : T P ≠ 0 := by
    intro z
    have g := DFunLike.congr_fun e P
    rw [AlgHom.comp_apply,z,map_zero,AlgHom.id_apply] at g
    exact ne g.symm
  rw [← a]
  exact step h (T P) nz (linearSubstitution c deg)

omit [Fintype J] in
theorem spanClasses (li : LinearIndependent K (cl ∘ f))
    (inside : ∀ j, v j ∈ span K (Set.range f)) (ind : LinearIndependent K v) :
    LinearIndependent K (cl ∘ v) := by
  apply ind.map
  apply Submodule.disjoint_def.mpr
  intro x hx z
  have incl : span K (Set.range v) ≤ span K (Set.range f) := span_le.mpr
    (by rintro _ ⟨j,rfl⟩;exact inside j)
  obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun K).mp (incl hx)
  change cl _ = 0 at z
  have e := Fintype.linearIndependent_iff.mp li c (by simpa [map_sum] using z)
  simp [e]

def FixedContact (S : Alphabet) (p : ℕ) :=
  ∀ (I : Type) [Fintype I] (y : I → Series), (∀ i, SolutionOn S (y i)) →
    LinearIndependent K (cl ∘ y) → (∀ i, y i ∈ fixedMod p) → contactList y

theorem basisContact (hp : p.Prime) (hs : PrimeSet S) (ord : OrderOfContact (S.erase p))
    (fix : FixedContact S p) (hf : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (cl ∘ f)) {r : ℕ} (a : Fin (r+1) → I)
    (big : span K (Set.range ((mobile p ∘ f) ∘ a)) = span K (Set.range (mobile p ∘ f)))
    (ind : LinearIndependent K ((mobile p ∘ f) ∘ a)) : contactList f := by
  let V := span K (Set.range f)
  have vf (i : I) : f i ∈ V := subset_span ⟨i,rfl⟩
  have sm (i : I) : mobile p (f i) ∈ span K (Set.range ((mobile p ∘ f) ∘ a)) := by
    rw [big];exact subset_span ⟨i,rfl⟩
  choose c eq using fun i => (mem_span_range_iff_exists_fun K).mp (sm i)
  let x := f ∘ a
  let y (i : I) := f i - ∑ j, c i j • x j
  have yv (i : I) : y i ∈ V :=
    V.sub_mem (vf i) (V.sum_mem fun j _ => V.smul_mem _ (vf (a j)))
  have yf (i : I) : y i ∈ fixedMod p := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change mobile p (y i) = 0
    rw [show y i = _ from rfl,map_sub,map_sum,sub_eq_zero]
    simpa [x] using (eq i).symm
  obtain ⟨J,b,inj,sp,lin⟩ := exists_linearIndependent' K y
  let : Fintype J := Fintype.ofInjective b inj
  have sub : V ≤ family hs := span_le.mpr (by
    rintro _ ⟨i,rfl⟩;exact (familyIff hs _).mpr (hf i))
  have hy : contactList (y ∘ b) := fix _ _ (fun j => (familyIff hs _).mp (sub (yv (b j))))
    (spanClasses li (fun j => yv (b j)) lin) (fun j => yf (b j))
  have h := mixedContact hp hs ord (fun j => yf (b j)) hy (f:=x) (fun j => hf _) ind
  apply contactSpan (LinearIndependent.of_comp cl li) h
  intro i
  let W := span K (Set.range (Sum.elim (y ∘ b) x))
  have low : span K (Set.range (y ∘ b)) ≤ W := span_le.mpr (by
    rintro _ ⟨j,rfl⟩;exact subset_span ⟨Sum.inl j,rfl⟩)
  rw [sp] at low
  have e : y i ∈ W := low (subset_span ⟨i,rfl⟩)
  have t : (∑ j, c i j • x j) ∈ W := W.sum_mem fun j _ =>
    W.smul_mem _ (subset_span ⟨Sum.inr j,rfl⟩)
  change f i ∈ W
  simpa only [y,sub_add_cancel] using W.add_mem e t

theorem orderStep (hp : p.Prime) (hs : PrimeSet S) (ord : OrderOfContact (S.erase p))
    (fix : FixedContact S p) : OrderOfContact S := by
  intro ι _ f hf li
  have e : formalInputs f (fun _ => 0) = assign PowerSeries.X f := by
    funext j;cases j <;> simp [formalInputs,assign]
  rw [e]
  obtain ⟨J,a,inj,sp,lin⟩ := exists_linearIndependent' K (mobile p ∘ f)
  let : Fintype J := Fintype.ofInjective a inj
  cases h : Fintype.card J with
  | zero =>
    let : IsEmpty J := Fintype.card_eq_zero_iff.mp h
    apply fix _ _ hf li
    intro i
    apply (Submodule.Quotient.mk_eq_zero _).mp
    have mem : mobile p (f i) ∈ span K (Set.range ((mobile p ∘ f) ∘ a)) := by
      rw [sp];exact subset_span ⟨i,rfl⟩
    obtain ⟨c,e⟩ := (mem_span_range_iff_exists_fun K).mp mem
    rw [Fintype.sum_empty] at e
    exact e.symm
  | succ r =>
    let t := (Fintype.equivFinOfCardEq h).symm
    apply basisContact hp hs ord fix hf li (a ∘ t) _ (lin.comp t t.injective)
    rw [← Function.comp_assoc, t.surjective.range_comp]
    exact sp

theorem pairOrder {q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (first : FixedContact {p,q} p) (last : FixedContact {q} q) :
    OrderOfContact {p,q} := by
  apply orderStep hp (by simp [PrimeSet];aesop) _ first
  rw [show ({p,q} : Alphabet).erase p = {q} by ext i; simp; grind]
  apply orderStep hq (by simpa [PrimeSet]) _ last
  simpa using emptyAlphabetContact
end ArticleI
