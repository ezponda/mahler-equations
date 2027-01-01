import ArticleOne.I4ContactoColumns
open ArticleI Polynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]
def level : Option Label → ℕ
  | none => 1
  | some a => a.level

theorem positiveDetected (hs : PrimeSet S) (x : S) (f : ι → Series)
    (B : ι → L → MvPolynomial S K) {n : ℕ} (g : Rot x.val)
    (prim : IsPrimitiveRoot (rootVal x.val g) (x.val^n))
    (inc : ∀ i, increment (f i) g = increment (expression S L (B i)) g)
    (A : ι → K[X]) (P : K[X]) {s q D : ℕ} (hs' : 0 < s) (J : Finset ℕ) (m : ℕ → ℕ)
    (pr : ∀ j ∈ J, Nat.Prime j) (other : x.val ∉ J)
    (cop : Nat.Coprime q x.val) (fac : ∀ j ∈ J, j^(m j) ∣ q)
    (loss : ∀ j ∈ J, s.factorization j < m j)
    (width : D < s) (degree : ∀ i, (A i).natDegree ≤ D) (dp : P.natDegree ≤ D)
    (support : ∀ z : Col B, (∀ j ∈ J, j^(m j) ∣ dil B z*level (lab B z)) → s ∣ dil B z)
    (k : ℕ) (a : L) (b : S →₀ ℕ) (dv : q ∣ index S b) (low : b x < n)
    (nz : (∑ i, (A i).coeff k • B i a).coeff b ≠ 0)
    (sep : a.val = none → 2*D < index S b ∧ ∃ r, D < r ∧ r ∣ index S b ∧
      ∀ z : Col B, lab B z = none → index S b ≤ 2*dil B z → r ∣ dil B z) :
    ∑ i, (A i : Series) * increment (f i) g ≠ (P : Series) := by
  have hp := hs x.val x.property
  have nd : ¬ x.val^n ∣ index S b := by
    rw [hp.pow_dvd_iff_le_factorization (indexPos hs b).ne',indexFactor hs]
    exact low.not_ge
  simp_rw [inc]
  refine positiveTest hp prim (fun i => expression S L (B i))
    (fun i => toSeed (expressionSpan hs x.val (B i))) A (polys B g) P (terms B hs g)
    (expressInc B hs g) ?_ hs' J m pr other cop fac loss width degree dp ?_ dv nd
    a.val ?_ k nz ?_
  · intro i
    by_contra v
    obtain ⟨z,_,e⟩ := polySource B g i 0 v
    exact (indexPos hs z.2.2.val).ne' e
  · intro i t h
    apply support t.1
    have e : lab B t.1 = some t.2.1.val := Option.mem_toFinset.mp t.2.1.property
    rw [e]
    exact h
  · intro e
    obtain ⟨big,r,w,dv',all⟩ := sep e
    refine ⟨big,r,w,dv',?_⟩
    intro i j v le
    obtain ⟨z,y,rfl⟩ := polySource B g i j v
    exact all z y le
  · rw [combinedExpression hs B]
    exact spot hs _ a b nz
