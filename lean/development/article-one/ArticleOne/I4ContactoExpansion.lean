import ArticleOne.I4ContactoFamily
open ArticleI
open scoped Classical
namespace I4Contacto
noncomputable section
variable {p : ℕ} {S : Alphabet} {L : Labels}
def conductor (p : ℕ) : Option Label → ℕ
  | none => 0
  | some a => a.level.factorization p
def cap (p : ℕ) (L : Labels) := L.sup (conductor p)

theorem splitTerms {c : ℕ} {u : Series}
    (h : u ∈ seedSpan (fun _ a => conductor p a ≤ c)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Term p) (E : Polynomial K),
      (∀ i, (x i).g = 1) ∧ (∀ i, (x i).a.level.factorization p ≤ c) ∧
      E.coeff 0 = 0 ∧ u = (E : Series) + ∑ i, (x i).ps := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,a,t,rfl⟩ := h
    cases a with
    | none =>
      refine ⟨Empty,inferInstance,Empty.elim,Polynomial.X^d,isEmptyElim,isEmptyElim,?_,?_⟩
      · simp [Polynomial.coeff_X_pow,hd.ne'.symm]
      · simp [basisSeed,seedSequence,impulseSeed,Vexpand hd.ne']
    | some a =>
      refine ⟨Unit,inferInstance,fun _ => ⟨a,d,hd,1,1⟩,0,fun _ => rfl,fun _ => t,by simp,?_⟩
      simp [Term.ps,rotateOne]
  | zero => exact ⟨Empty,inferInstance,Empty.elim,0,isEmptyElim,isEmptyElim,by simp,by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨I,hI,x,E,g,k,z,rfl⟩ := hu
    obtain ⟨J,hJ,y,B,l,m,w,rfl⟩ := hv
    refine ⟨I ⊕ J,inferInstance,Sum.elim x y,E+B,?_,?_,by simp [z,w],?_⟩
    · exact Sum.rec g l
    · exact Sum.rec k m
    · rw [Fintype.sum_sum_type,Polynomial.coe_add]
      simp only [Sum.elim_inl,Sum.elim_inr]
      abel
  | smul a u _ hu =>
    obtain ⟨I,hI,x,E,g,k,z,rfl⟩ := hu
    refine ⟨I,hI,fun i => {x i with c := a*(x i).c},Polynomial.C a*E,g,k,?_,?_⟩
    · simp [z]
    · rw [smul_add,Finset.smul_sum,Polynomial.coe_mul,Polynomial.coe_C]
      simp [Term.ps,mul_smul,PowerSeries.smul_eq_C_mul]

lemma expressionSpan (hs : PrimeSet S) (p : ℕ) (A : L → MvPolynomial S K) :
    expression S L A ∈ seedSpan (fun _ a => conductor p a ≤ cap p L) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨index S b,indexPos hs b,i.val,
    Finset.le_sup (f := conductor p) i.property,rfl⟩

theorem zeroExpression {m l n d : ℕ} (hp : p.Prime) (hs : PrimeSet S)
    (A : L → MvPolynomial S K) (loss : l + cap p L < m)
    (high : p^m ∣ d) (low : ¬ p^n ∣ d) (a : Option Label) {v : K} (hv : v ≠ 0)
    (det : expression S L A - v • V d (basisSeed a) ∈ avoids d a) :
    ∃ (g : Rot p) (R : RatFunc K), g^(p^n) = 1 ∧
      Represents R (increment (expression S L A) g) ∧
      p^l ≤ max R.denom.natDegree R.num.natDegree := by
  obtain ⟨I,hI,x,E,e,co,z,eq⟩ := splitTerms (expressionSpan hs p A)
  rw [eq] at det
  obtain ⟨ξ,root,t⟩ := zeroTest hp loss x e co E z high low a hv det
  let g : Rot p := ⟨ξ,n,root⟩
  let F := emb E + ∑ i, (x i).rat
  have rep : Represents F (expression S L A) := by
    rw [eq]
    exact (polyRep E).add (sumRep _ _ fun i => (x i).rep)
  exact ⟨g,rot ξ F-F,Subtype.ext root,(rep.rotate g).sub rep,t⟩
