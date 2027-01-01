import ArticleOne.I4ContactoExpansion
open ArticleI Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]
-- Exact.EdgeBand.labelOfExpression with the coefficient and index retained.
theorem spot (hs : PrimeSet S) (A : L → MvPolynomial S K)
    (i : L) (a : S →₀ ℕ) (nz : (A i).coeff a ≠ 0) :
    expression S L A - (A i).coeff a • V (index S a) (basisSeed i.val) ∈
      avoids (index S a) i.val := by
  let W := avoids (index S a) i.val
  rw [expression,← add_sum_erase _ _ (mem_univ i),add_sub_right_comm]
  apply W.add_mem
  · rw [applyOp,← add_sum_erase _ _ (MvPolynomial.mem_support_iff.mpr nz),
      add_sub_cancel_left]
    apply W.sum_mem
    intro b hb
    apply W.smul_mem
    exact Submodule.subset_span ⟨_,indexPos hs b,i.val,
      Or.inl (fun z => (mem_erase.mp hb).1 (indexInj hs z)),rfl⟩
  apply W.sum_mem
  intro j hj
  rw [applyOp]
  apply W.sum_mem
  intro b _
  apply W.smul_mem
  exact Submodule.subset_span ⟨_,indexPos hs b,j.val,
    Or.inr (fun z => (mem_erase.mp hj).1 (Subtype.ext z)),rfl⟩

theorem zeroDetected (hs : PrimeSet S) (x : S) (f : ι → Series)
    (A : ι → L → MvPolynomial S K) {l m n : ℕ}
    (inc : ∀ (g : Rot x.val), g^(x.val^n) = 1 → ∀ i,
      increment (f i) g = increment (expression S L (A i)) g)
    (loss : l + cap x.val L < m) (w : ι → K) (j : L) (b : S →₀ ℕ)
    (lo : m ≤ b x) (hi : b x < n) (nz : (∑ i, w i • A i j).coeff b ≠ 0) :
    ∃ (g : Rot x.val) (R : RatFunc K), g^(x.val^n) = 1 ∧
      Represents R (increment (∑ i, w i • f i) g) ∧
      x.val^l ≤ max R.denom.natDegree R.num.natDegree := by
  let B := fun j => ∑ i, w i • A i j
  have hp := hs x.val x.property
  have div : ∀ t, x.val^t ∣ index S b ↔ t ≤ b x := by
    intro t
    rw [hp.pow_dvd_iff_le_factorization (indexPos hs b).ne',indexFactor hs]
  obtain ⟨g,R,e,h,deg⟩ := zeroExpression hp hs B loss ((div m).mpr lo)
    (fun u => hi.not_ge ((div n).mp u)) j.val nz (spot hs B j b nz)
  refine ⟨g,R,e,?_,deg⟩
  rw [← show (∑ i, w i • expression S L (A i)) = expression S L B from combinedExpression hs A w] at h
  have t (u : ι → Series) : increment (∑ i, w i • u i) g = ∑ i, w i • increment (u i) g := by
    simp [increment,map_sum,map_smul,smul_sub,Finset.sum_sub_distrib]
  rw [t] at h ⊢
  simp_rw [inc g e]
  exact h

theorem fixedZero (hs : PrimeSet S) (x : S) (f : ι → Series)
    (sol : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val) :
    ∃ (T : Alphabet) (L : Labels) (h : S ⊆ T) (D : MvPolynomial T K)
      (N : ι → L → MvPolynomial T K), PrimeSet T ∧
      (∀ i, applyOp T (1-MvPolynomial.X (includePrime h x)*D) (f i) = expression T L (N i)) ∧
      ∀ (n l m : ℕ), l + cap x.val L < m → ∀ (w : ι → K) (j : L) (b : T →₀ ℕ),
      m ≤ b (includePrime h x) → b (includePrime h x) < n →
      (∑ i, w i • packet (includePrime h x) D n (N i) j).coeff b ≠ 0 →
      ∃ (g : Rot x.val) (R : RatFunc K), g^(x.val^n) = 1 ∧
        Represents R (increment (∑ i, w i • f i) g) ∧
        x.val^l ≤ max R.denom.natDegree R.num.natDegree := by
  obtain ⟨T,L,h,D,N,ht,eq,inc⟩ := familyPacket hs x sol fix
  exact ⟨T,L,h,D,N,ht,eq,fun n _ _ loss =>
    zeroDetected ht (includePrime h x) f (fun i => packet _ D n (N i)) (inc n) loss⟩
