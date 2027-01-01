import Exact.SparseRow

/-! A support restriction survives the enlargement to a common alphabet.
An individual primitive coordinate is separated from all the others. -/
noncomputable section
namespace ArticleI
open scoped Classical

def seedSpan (ok : ℕ → Option Label → Prop) : Submodule K Series := Submodule.span K
  {f | ∃ d : ℕ, 0 < d ∧ ∃ a : Option Label, ok d a ∧ f = V d (basisSeed a)}

theorem restrictedExpression {R : Series} {ok : ℕ → Option Label → Prop} (hr : R ∈ seedSpan ok) :
    ∃ (D : Alphabet) (B : Labels), PrimeSet D ∧
      ∀ (T : Alphabet) (L : Labels), PrimeSet T → D ⊆ T → B ⊆ L →
      ∃ A : L → MvPolynomial T K, R = expression T L A ∧
        ∀ i : L, ∀ t, (A i).coeff t ≠ 0 → ok (index T t) i.val := by
  induction hr using Submodule.span_induction with
  | mem f h =>
    obtain ⟨d,hd,i,allow,rfl⟩ := h
    refine ⟨d.primeFactors,{i},fun _ h => (Nat.mem_primeFactors.mp h).1,?_⟩
    intro T L ht sub b
    obtain ⟨a,e⟩ := indexCovers ht hd sub
    let j : L := ⟨i,b (Finset.mem_singleton_self i)⟩
    refine ⟨fun k => if k = j then MvPolynomial.monomial a 1 else 0,?_,?_⟩
    · rw [expression,Finset.sum_eq_single j]
      · simp [opMonomial,e,j,basisSeed]
      · intro k _ h
        simp [h,opZero]
      · simp
    intro k t ne
    dsimp only at ne
    split at ne
    next eq =>
      subst k
      by_cases z : a = t
      · subst t
        rw [e];exact allow
      simp [MvPolynomial.coeff_monomial,z] at ne
    simp at ne
  | zero =>
    refine ⟨∅,∅,by simp [PrimeSet],?_⟩
    intro T L _ _ _
    exact ⟨fun _ => 0,by simp [expression,opZero],by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨D,B,hD,hx⟩ := hx
    obtain ⟨E,C,hE,hy⟩ := hy
    refine ⟨D ∪ E,B ∪ C,primeUnion hD hE,?_⟩
    intro T L ht hd hb
    obtain ⟨A,hA,good⟩ := hx T L ht (Finset.Subset.trans Finset.subset_union_left hd)
      (Finset.Subset.trans Finset.subset_union_left hb)
    obtain ⟨G,hG,goodG⟩ := hy T L ht (Finset.Subset.trans Finset.subset_union_right hd)
      (Finset.Subset.trans Finset.subset_union_right hb)
    refine ⟨fun i => A i + G i,by simp [hA,hG,expression,opAdd,Finset.sum_add_distrib],?_⟩
    intro i t ne
    by_cases v : (A i).coeff t = 0
    · exact goodG _ _ (by simpa [v] using ne)
    exact good i t v
  | smul a x _ hx =>
    obtain ⟨D,B,hD,hx⟩ := hx
    refine ⟨D,B,hD,?_⟩
    intro T L ht hd hb
    obtain ⟨A,hA,good⟩ := hx T L ht hd hb
    refine ⟨fun i => MvPolynomial.C a * A i,?_,?_⟩
    · rw [hA,expression,expression,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [opMul ht _ _ (basisZero _),opC]
    intro i t ne
    rw [MvPolynomial.coeff_C_mul] at ne
    exact good i t (right_ne_zero_of_mul ne)

def avoids (d : ℕ) (a : Option Label) := seedSpan fun e b => e ≠ d ∨ b ≠ a

theorem primitiveSpot {d : ℕ} (hd : 0 < d) (a : Option Label) :
    V d (basisSeed a) ∉ avoids d a := by
  intro mem
  obtain ⟨D,B,hD,build⟩ := restrictedExpression mem
  let T := d.primeFactors ∪ D
  let L : Labels := insert a B
  have ht : PrimeSet T := primeUnion (fun _ h => (Nat.mem_primeFactors.mp h).1) hD
  obtain ⟨A,e,good⟩ := build T L ht Finset.subset_union_right (Finset.subset_insert _ _)
  obtain ⟨t,et⟩ := indexCovers ht hd Finset.subset_union_left
  let i : L := ⟨a,Finset.mem_insert_self _ _⟩
  let C : L → MvPolynomial T K := fun k => if k = i then MvPolynomial.monomial t 1 else 0
  have h : expression T L C = V d (basisSeed a) := by
    rw [expression,Finset.sum_eq_single i]
    · simp [C,opMonomial,et,i]
    · intro j _ ne; simp [C,ne,opZero]
    · simp
  have z := good i t (by rw [← expressionInjective ht (h.trans e)];simp [C])
  simp [et,i] at z
end ArticleI
