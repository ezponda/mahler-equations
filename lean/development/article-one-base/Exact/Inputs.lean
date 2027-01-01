import Exact.Offer

/-! Independent obligations for the prescribed-point route. No vanishing
at the numerical solution, separation, or arithmetic independence enters
the construction of the polynomial or the order estimate. -/
noncomputable section
namespace ArticleI
open MvPolynomial
variable {ι : Type} {S : Alphabet}

/-- The degree in the variables other than z is measured jointly. -/
def Degrees (H d : ℕ) (P : MvPolynomial (Option ι) K) :=
  ∀ a ∈ P.support, a none ≤ H ∧ a.degree ≤ d + a none

def OrderOfContact (S : Alphabet) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn S (f i)) →
    LinearIndependent K (cl ∘ f) → ∀ d : ℕ, ∃ C : ℕ,
    ∀ H : ℕ, ∀ P : MvPolynomial (Option I) K, P ≠ 0 → Degrees H d P →
    ∃ n ≤ C*(H+1), PowerSeries.coeff n (aeval (formalInputs f (fun _ => 0)) P) ≠ 0

def cutList {f : ι → Series} (hs : PrimeSet S) (a : ∀ i, PrefixData S (f i)) (H M : ℕ) :=
  fun i => prefixAt hs (a i) H (M^5)

/-- The order bound after rational translation, needed before choosing P.
It suffices to check this on the finite integer candidates. -/
def TruncatedOrder (S : Alphabet) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn S (f i)) →
    LinearIndependent K (cl ∘ f) → ∀ (hs : PrimeSet S) (a : ∀ i, PrefixData S (f i)),
    ∀ d : ℕ, ∃ J N : ℕ, 1 < J ∧ ∀ M H : ℕ, N < M → 2^M ≤ H → H ≤ 4^M →
    ∀ E : List ℤ, (∀ x ∈ E, 0 ≤ x ∧ x ≤ H) →
    ∀ (L m : ℕ) (P : MvPolynomial (Option I) K), P ≠ 0 → Offer E L m d P →
    ∃ w : ℕ, w+M^2 ≤ J*H ∧ PowerSeries.coeff w (aeval (formalInputs f (cutList hs a H M)) P) ≠ 0

/-- A collision modulo R over the coefficient field. Any nonzero clearing
scalar is absorbed into the cofactor. This assertion makes sense even for
dependent lists and for polynomials which do not vanish at the point. -/
def ShortRelation (S : Alphabet) (α : K) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn S (f i)) →
    ∀ R : MvPolynomial I K, R ≠ 0 → ∀ (hs : PrimeSet S) (a : ∀ i, PrefixData S (f i)),
    ∀ b : ℕ, 0 < b → ∃ d c N : ℕ, 0 < d ∧ ∀ M H : ℕ, N < M → 2^M ≤ H → H ≤ 4^M →
    ∀ v : I → K, Values (cutList hs a H M) α (embed ∘ v) →
    ∀ E : List ℤ, (∀ x ∈ E, 0 ≤ x ∧ x ≤ H) → E.Nodup → H+1 ≤ 16*M^2*E.length →
    ∃ P : MvPolynomial (Option I) K, P ≠ 0 ∧ Offer E (M^2/b) (c*M) d P ∧
      R ∣ bind₁ (specialInputs α v) P

theorem earliest {L w : ℕ} {u : Series} (le : w ≤ L)
    (ne : PowerSeries.coeff w u ≠ 0) :
    ∃ i ≤ w, (∀ j < i, PowerSeries.coeff j u = 0) ∧ PowerSeries.coeff i u ≠ 0 ∧ i ≤ L := by
  classical
  have h : ∃ i, PowerSeries.coeff i u ≠ 0 := ⟨_,ne⟩
  exact ⟨_,Nat.find_min' h ne,fun j hj => not_not.mp (Nat.find_min h hj),
    Nat.find_spec h,(Nat.find_min' h ne).trans le⟩
end ArticleI
