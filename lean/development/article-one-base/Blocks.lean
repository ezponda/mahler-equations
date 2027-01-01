import Roots
import Mathlib.Algebra.Polynomial.Expand
noncomputable section
namespace ArticleI.Roots
open Finset Polynomial
open scoped Classical

def Block (q : ℕ) (u : Series) :=
  ∃ D : Polynomial K, D.coeff 0 = 1 ∧
    AllowedRHS (∑ i ∈ D.support, D.coeff i • V (q^i) u)

theorem descend {u : Series} (e : rayEquation u) : ∃ q, Primitive q ∧ Block q u := by
  obtain ⟨q,D,hq,unit,rhs⟩ := e
  obtain ⟨r,k,hr,hk,rfl⟩ := root q hq
  have sup : (expand K k D).support = D.support.image (fun i => i*k) := by
    ext i
    rw [Polynomial.mem_support_iff,coeff_expand hk,mem_image]
    constructor
    · split
      next h => intro ne; exact ⟨i/k,Polynomial.mem_support_iff.mpr ne,Nat.div_mul_cancel h⟩
      simp
    · rintro ⟨j,hj,rfl⟩
      rw [if_pos (dvd_mul_left _ _),Nat.mul_div_cancel _ hk]
      exact Polynomial.mem_support_iff.mp hj
  refine ⟨r,hr,expand K k D,by simp [coeff_expand hk,unit],?_⟩
  rw [sup,sum_image (fun _ _ _ _ eq => Nat.eq_of_mul_eq_mul_right hk eq)]
  simp_rw [coeff_expand_mul hk,fun i => show r^(i*k) = (r^k)^i by rw [mul_comm,pow_mul]]
  exact rhs

theorem supported {q : ℕ} (hq : 2 ≤ q) {u : Series}
    (hz : PowerSeries.constantCoeff u = 0) (h : Block q u) :
    SolutionOn q.primeFactors u := by
  let S := q.primeFactors
  have hs : PrimeSet S := fun _ h => Nat.prime_of_mem_primeFactors h
  obtain ⟨a,ha⟩ := indexCovers hs (show 0 < q by omega) (Finset.Subset.refl _)
  obtain ⟨D,unit,rhs⟩ := h
  let M (i : ℕ) : MvPolynomial S K := MvPolynomial.C (D.coeff i) *
    MvPolynomial.monomial (i • a) 1
  have ix (i : ℕ) : index S (i • a) = q^i := by
    induction i with
    | zero => simp [index]
    | succ i ih => rw [succ_nsmul,indexAdd,ih,ha,pow_succ]
  refine ⟨hs,hz,∑ i ∈ D.support, M i,?_,?_⟩
  · have eq : MvPolynomial.constantCoeff (∑ i ∈ D.support, M i) = 1 := by
      rw [map_sum,sum_eq_single_of_mem 0 (Polynomial.mem_support_iff.mpr (by rw [unit]; exact one_ne_zero))]
      · simp [M,unit]
      intro i _ ne
      have n : i • a ≠ 0 := by
        intro z
        have j := ix i
        rw [z] at j
        have o : 1 = q^i := by simpa [index] using j
        exact (one_lt_pow₀ (show 1 < q by omega) ne).ne o
      have na : a ≠ 0 := by intro e; apply n; simp [e]
      simp [M,MvPolynomial.constantCoeff_monomial,na,ne]
    intro zero
    rw [zero,map_zero] at eq
    exact zero_ne_one eq
  · let L : MvPolynomial S K →+ Series :=
      { toFun := fun P => applyOp S P u
        map_zero' := opZero _
        map_add' := fun P Q => opAdd P Q _ }
    change AllowedRHS (L _)
    rw [map_sum]
    have e (i : ℕ) : L (M i) = D.coeff i • V (q^i) u := by
      change applyOp S (M i) u = _
      unfold M; rw [opMul hs _ _ hz,opC,opMonomial,ix]
    simp_rw [e]
    exact rhs



def Single :=
  ∀ (T : Alphabet) (b : ℕ), 2 ≤ b → ∀ (q : ℕ), Primitive q → 3 ≤ q.primeFactors.card →
  ∀ (I : Type) [Fintype I] (g : I → Series),
    (∀ i, SolutionOn T (g i)) → (∀ i, rationalCoefficients (g i)) →
    (∀ i, Block q (g i)) → ¬ withinPair g → LinearIndependent K (cl ∘ g) →
    ∀ z, Values g (1/(b:K)) z → AlgebraicIndependent ℚ z

def Pure :=
  ∀ (T : Alphabet) (b : ℕ), 2 ≤ b → ∀ (I : Type) [Fintype I] (g : I → Series)
    (q : I → ℕ), (∀ i, SolutionOn T (g i)) → (∀ i, rationalCoefficients (g i)) →
    (∀ i, Primitive (q i)) → (∀ i, Block (q i) (g i)) →
    (∀ i j m n, 0 < m → 0 < n → q i ^ (m : ℕ) = q j ^ (n : ℕ) → q i = q j) →
    (∃ i j, q i ≠ q j) → LinearIndependent K (cl ∘ g) →
    ∀ z, Values g (1/(b:K)) z →
    (∀ r ∈ Set.range q, AlgebraicIndependent ℚ (fun i : {i // q i = r} => z i)) →
    AlgebraicIndependent ℚ z

theorem rays (two : TwoPrimes) (one : Single) (join : Pure) : rayInput := by
  intro T b hb I fi g sol rat eq outside li z vals
  choose q prim block using fun i => descend (eq i)
  have group (J : Type) [Fintype J] (a : J → I) (inj : Function.Injective a)
      (r : ℕ) (pr : Primitive r) (same : ∀ i, q (a i) = r) :
      AlgebraicIndependent ℚ (z ∘ a) := by
    by_cases h : withinPair (g ∘ a)
    · obtain ⟨p,s,hp,hs,ne,ok⟩ := h
      have ind := (atPointIff (reciprocalDisc hb)).mp
        (two p s hp hs ne _ (reciprocalDisc hb))
      exact (ind J _ ok (li.comp a inj) _ (fun i => vals _)).restrictScalars
        (algebraMap ℚ K).injective
    have data (i : J) : Block r (g (a i)) := (same i) ▸ block (a i)
    by_cases small : r.primeFactors.card ≤ 2
    · have hp : PrimeSet r.primeFactors := fun _ h => Nat.prime_of_mem_primeFactors h
      have ind := (atPointIff (reciprocalDisc hb)).mp
        (smallAlphabet two _ hp small _ (reciprocalDisc hb))
      exact (ind J (g ∘ a) (fun i => supported pr.1 (sol _).2.1 (data i))
        (li.comp a inj) _ (fun i => vals _)).restrictScalars (algebraMap ℚ K).injective
    exact one T b hb r pr (by omega) J (g ∘ a) (fun i => sol _) (fun i => rat _)
      (fun i => (same i) ▸ block (a i)) h (li.comp a inj) _ (fun i => vals _)
  by_cases diff : ∃ i j, q i ≠ q j
  · apply join T b hb I g q sol rat prim block
      (fun i j _ _ => unique (prim i) (prim j)) diff li z vals
    rintro _ ⟨i,rfl⟩
    exact group _ Subtype.val Subtype.val_injective _ (prim i) (fun j => j.property)
  push Not at diff
  cases isEmpty_or_nonempty I with
  | inl h => exact (outside ⟨2,3,by decide,by decide,by decide,fun i => isEmptyElim i⟩).elim
  | inr h =>
    obtain ⟨i⟩ := h
    exact group I id Function.injective_id _ (prim i) (fun j => diff j i)
end ArticleI.Roots
