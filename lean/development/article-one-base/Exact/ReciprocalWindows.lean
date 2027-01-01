import Exact.AuxiliarySpan

/-! A conditional endpoint for the reciprocal branch. The outstanding
input is a construction of signed windows and the ray subfamily. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {J : Type} {b : ℕ}

theorem smallAlphabet (two : TwoPrimes) (S : Alphabet) (hs : PrimeSet S)
    (size : S.card ≤ 2) (α : K) (ha : InDisc α) : AtPoint S α := by
  rcases show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega with h|h|h
  · rw [Finset.card_eq_zero.mp h]
    exact pairSubalphabet (two 2 3 (by decide) (by decide) (by decide) α ha)
      (by decide) (by decide) (Finset.empty_subset _)
  · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h
    obtain ⟨q,hq,pq⟩ := Nat.exists_infinite_primes (p+1)
    have hp := hs p (by simp)
    exact pairSubalphabet (two p q hp pq (by omega) α ha) hp pq (by simp)
  obtain ⟨p,q,ne,rfl⟩ := Finset.card_eq_two.mp h
  exact two p q (hs p (by simp)) (hs q (by simp)) ne α ha

theorem atReciprocal {F : Series} {v : ℂ}
    (h : HasSum (term F (embed (1/(b:K)))) v) :
    HasSum (reciprocalTerm b (component F)) v := by
  apply h.congr_fun
  intro i
  simp [reciprocalTerm,component,term,div_eq_mul_inv]

def filtered (g : J → Series) (P : MvPolynomial J ℚ) (W : Polynomial K) :=
  (W : Series) * aeval g (MvPolynomial.map (algebraMap ℚ K) P)

def windowAt (g : J → Series) (z : J → ℂ) (P : MvPolynomial J ℚ) (k w : ℕ) :=
  ∃ (x M : ℕ) (W : Polynomial K) (A : MvPolynomial J K),
    let F := component (filtered g P W)
    let G := component (aeval g A)
    let j := embed (W.coeff 0)
    let Y := aeval z A
    w ≤ x ∧ 0 < M ∧ (∀ i, x-w ≤ i → i < x → F i = 0) ∧
    (∀ i < x-w, ∃ d : ℤ, (M : ℂ)*F i = d) ∧
    (∀ n ≤ w, F (x+n) = j*G n) ∧
    (∀ i : ℕ, ‖(M : ℂ)*(F (x+(i+(w+1)))-j*G (i+(w+1)))‖ ≤ (w:ℝ)^k*((i:ℝ)+1)^k) ∧
    1 ≤ (w:ℝ)^k * ‖(M : ℂ)*j*Y‖ ∧ ‖(M : ℂ)*j*Y‖ ≤ (w:ℝ)^k

def mixedWindows (g : J → Series) (z : J → ℂ) (rays : Set J) :=
  ∀ P : MvPolynomial J ℚ, P ≠ 0 → ¬ (P.vars : Set J) ⊆ rays →
    ∃ k : ℕ, ∀ N : ℕ, ∃ w ≥ N, windowAt g z P k w

theorem windowIndependence (hb : 2 ≤ b) {g : J → Series} {z : J → ℂ}
    (v : Values g (1/(b:K)) z) {rays : Set J}
    (ray : AlgebraicIndependent ℚ (z ∘ (Subtype.val : rays → J)))
    (make : mixedWindows g z rays) : AlgebraicIndependent ℚ z := by
  apply algebraicIndependent_iff.mpr
  intro P van
  by_contra nz
  have mixed : ¬ (P.vars : Set J) ⊆ rays := by
    intro sub
    obtain ⟨Q,e⟩ := exists_rename_eq_of_vars_subset_range P
      (Subtype.val : rays → J) Subtype.val_injective (fun j hj => ⟨⟨j,sub hj⟩,rfl⟩)
    rw [← e,aeval_rename] at van
    rw [algebraicIndependent_iff.mp ray _ van,map_zero] at e
    exact nz e.symm
  obtain ⟨k,build⟩ := make P nz mixed
  obtain ⟨N,work⟩ := windowTail hb k
  obtain ⟨w,hw,x,M,W,A,le,_,left,clear,right,growth,low,up⟩ := build N
  have zero := productSum (polynomialSum W (1/(b:K)))
    (evaluatePolynomial v (MvPolynomial.map (algebraMap ℚ K) P))
  rw [aeval_map_algebraMap K z P,van,mul_zero] at zero
  exact work w hw x M _ _ _ _ le left clear (atReciprocal (evaluatePolynomial v A))
    right growth low up (atReciprocal zero)

def rayEquation (u : Series) :=
  ∃ (q : ℕ) (D : Polynomial K), 2 ≤ q ∧ D.coeff 0 = 1 ∧
    AllowedRHS (∑ i ∈ D.support, D.coeff i • V (q^i) u)

def rationalCoefficients (u : Series) :=
  ∀ n : ℕ, ∃ d : ℚ, PowerSeries.coeff n u = algebraMap ℚ K d

end ArticleI
