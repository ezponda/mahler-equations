import Exact.Operators
import Exact.Quasipolynomial

/-! Polynomial coordinates after a finite enlargement, and the formal
solvability test for the original scalar equation. -/
noncomputable section
namespace ArticleI
open scoped Classical
abbrev Labels := Finset (Option Label)
def basisSeed (a : Option Label) := seed (seedSequence a)
def expression (S : Alphabet) (L : Labels) (A : L → MvPolynomial S K) : Series :=
  ∑ i, applyOp S (A i) (basisSeed i.val)

theorem basisZero (a : Option Label) : PowerSeries.constantCoeff (basisSeed a) = 0 := by
  simp [basisSeed,seed,← PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem primeUnion {S T : Alphabet} (hs : PrimeSet S) (ht : PrimeSet T) : PrimeSet (S ∪ T) := by
  intro p h
  exact (Finset.mem_union.mp h).elim (hs p) (ht p)

theorem finiteExpression {R : Series} (hr : R ∈ seedSpace) :
    ∃ (D : Alphabet) (B : Labels), PrimeSet D ∧
      ∀ (T : Alphabet) (L : Labels), PrimeSet T → D ⊆ T → B ⊆ L →
      ∃ A : L → MvPolynomial T K, R = expression T L A := by
  induction hr using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,i,rfl⟩ := h
    refine ⟨d.primeFactors,{i},fun _ h => (Nat.mem_primeFactors.mp h).1,?_⟩
    intro T L ht sub b
    obtain ⟨a,e⟩ := indexCovers ht hd sub
    let j : L := ⟨i,b (Finset.mem_singleton_self i)⟩
    refine ⟨fun k => if k = j then MvPolynomial.monomial a 1 else 0,?_⟩
    rw [expression,Finset.sum_eq_single j]
    · simp [opMonomial,e,j,basisSeed]
    · intro k _ h
      simp [h,opZero]
    · simp
  | zero =>
    refine ⟨∅,∅,by simp [PrimeSet],?_⟩
    intro T L _ _ _
    exact ⟨fun _ => 0,by simp [expression,opZero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨D,B,hD,hx⟩ := hx
    obtain ⟨E,C,hE,hy⟩ := hy
    refine ⟨D ∪ E,B ∪ C,primeUnion hD hE,?_⟩
    intro T L ht hd hb
    obtain ⟨A,hA⟩ := hx T L ht (Finset.Subset.trans Finset.subset_union_left hd)
      (Finset.Subset.trans Finset.subset_union_left hb)
    obtain ⟨G,hG⟩ := hy T L ht (Finset.Subset.trans Finset.subset_union_right hd)
      (Finset.Subset.trans Finset.subset_union_right hb)
    exact ⟨fun i => A i + G i,by simp [hA,hG,expression,opAdd,Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨D,B,hD,hx⟩ := hx
    refine ⟨D,B,hD,?_⟩
    intro T L ht hd hb
    obtain ⟨A,hA⟩ := hx T L ht hd hb
    refine ⟨fun i => MvPolynomial.C a * A i,?_⟩
    rw [hA,expression,expression,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [opMul ht _ _ (basisZero _),opC]

theorem scalarCriterion {S : Alphabet} (hs : PrimeSet S)
    (P : MvPolynomial S K) (hp : P ≠ 0) {R : Series} (hr : AllowedRHS R) :
    ∃ (T : Alphabet) (L : Labels) (h : S ⊆ T) (A : L → MvPolynomial T K),
      PrimeSet T ∧ widen h P ≠ 0 ∧ R = expression T L A ∧
      ((∃! f : Series, PowerSeries.constantCoeff f = 0 ∧ applyOp S P f = R ∧ Converges f) ↔
        ∀ i, ∃ B : MvPolynomial T K, MvPolynomial.constantCoeff B = 1 ∧ widen h P ∣ B*A i) := by
  obtain ⟨D,L,hd,build⟩ := finiteExpression (rationalSeedSpace hr)
  let T := S ∪ D
  have ht := primeUnion hs hd
  have h : S ⊆ T := Finset.subset_union_left
  obtain ⟨A,e⟩ := build T L ht Finset.subset_union_right (by rfl)
  refine ⟨T,L,h,A,ht,widenNe h hp,e,?_⟩
  let labels : ↥L ↪ Option Label := ⟨Subtype.val,Subtype.val_injective⟩
  rw [← primitiveCriterion ht labels A (widen h P)]
  constructor
  · rintro ⟨f,⟨hz,hf,_⟩,_⟩
    exact ⟨f,hz,(widenAction hs ht h P hz).trans (hf.trans e)⟩
  · rintro ⟨f,hz,hf⟩
    have eq : applyOp S P f = R := (widenAction hs ht h P hz).symm.trans (hf.trans e.symm)
    refine ⟨f,⟨hz,eq,converges (S:=S) ⟨hs,hz,P,hp,eq.symm ▸ hr⟩⟩,?_⟩
    rintro g ⟨z,t,_⟩
    exact uniqueness hs hp (z.trans hz.symm) (t.trans eq.symm)
end ArticleI
