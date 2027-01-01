import ArticleOne.I4ContactoTruncation
import Exact.SectionFamily
open ArticleI MvPolynomial Finset
open scoped Classical
namespace I4Contacto
noncomputable section
variable {S : Alphabet} {L : Labels} {ι : Type} [Fintype ι]
def cut (x : S) (n : ℕ) (P : MvPolynomial S K) :=
  ∑ b ∈ P.support.filter (fun b => b x < n), monomial b (P.coeff b)
lemma cutCoeff (x : S) (n : ℕ) (P : MvPolynomial S K) (b : S →₀ ℕ) :
    (cut x n P).coeff b = if b x < n then P.coeff b else 0 := by
  rw [cut,coeff_sum]
  simp [coeff_monomial,mem_support_iff]
  by_cases z : P.coeff b = 0 <;> simp [z]

lemma cutIncrement (hs : PrimeSet S) (x : S) (n : ℕ) (P : MvPolynomial S K)
    (g : Rot x.val) (e : g^(x.val^n) = 1) (u : Series) :
    increment (applyOp S P u) g = increment (applyOp S (cut x n P) u) g := by
  rw [incrementOp hs,incrementOp hs]
  apply Eq.trans (b := ∑ b ∈ P.support.filter (fun b => b x < n),
    P.coeff b • V (index S b) (increment u (g^(index S b))))
  · symm
    apply Finset.sum_subset (filter_subset _ _)
    intro b hb h
    have le : n ≤ b x := le_of_not_gt (fun t => h (mem_filter.mpr ⟨hb,t⟩))
    have div : x.val^n ∣ index S b := by
      rwa [(hs _ x.property).pow_dvd_iff_le_factorization (indexPos hs b).ne',indexFactor hs]
    obtain ⟨k,hk⟩ := div
    rw [hk,pow_mul,e,one_pow,increment,rotateOne,sub_self,Vexpand (show x.val^n*k ≠ 0 by
      rw [← hk]; exact (indexPos hs b).ne'),map_zero,smul_zero]
  · apply Finset.sum_congr
    · ext b
      simp only [mem_filter,mem_support_iff,cutCoeff]
      split <;> simp_all
    · intro b hb
      have t := mem_support_iff.mp hb
      rw [cutCoeff] at t ⊢
      split <;> simp_all

def packet (x : S) (D : MvPolynomial S K) (n : ℕ) (A : L → MvPolynomial S K) :=
  fun i => cut x n (sectionSum x D n * A i)

theorem familyPacket (hs : PrimeSet S) (x : S) {f : ι → Series}
    (sol : ∀ i, SolutionOn S (f i)) (fix : ∀ i, f i ∈ fixedMod x.val) :
    ∃ (T : Alphabet) (L : Labels) (h : S ⊆ T) (D : MvPolynomial T K)
      (N : ι → L → MvPolynomial T K), PrimeSet T ∧
      (∀ i, applyOp T (1-X (includePrime h x)*D) (f i) = expression T L (N i)) ∧
      ∀ n (g : Rot x.val), g^(x.val^n) = 1 → ∀ i, increment (f i) g =
        increment (expression T L (packet (includePrime h x) D n (N i))) g := by
  obtain ⟨T,L,h,P,N,ht,⟨B,hb⟩,eq,_⟩ := sectionFamily hs x sol fix
  have ep : widen h P = 1-X (includePrime h x)*widen h B := by
    have t := congrArg (widen h) hb
    rw [map_sub,map_one,map_mul] at t
    rw [← show 1 - widen h P = X (includePrime h x)*widen h B from by simpa [widen,includePrime] using t,sub_sub_cancel]
  simp_rw [ep] at eq
  refine ⟨T,L,h,widen h B,N,ht,eq,?_⟩
  intro n g ge i
  refine (incrementFormula ht (includePrime h x) (widen h B) (sol i).2.1 n g ge).trans ?_
  rw [eq i,expressionAction ht,expression,expression]
  simp only [increment,map_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => cutIncrement ht (includePrime h x) n _ g ge _
