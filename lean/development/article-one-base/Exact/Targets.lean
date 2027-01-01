import Exact.Imports

/-! Article I, Edition 08. Scalar targets defined independently of the verification.
The coefficient field is the actual relative algebraic closure inside ℂ.
A value must be witnessed by a convergent sum. -/
noncomputable section
namespace ArticleI
open Polynomial
abbrev K := ↥(algebraicClosure ℚ ℂ)
abbrev Series := PowerSeries K
abbrev embed : K →+* ℂ := algebraMap K ℂ

def InDisc (α : K) := α ≠ 0 ∧ ‖embed α‖ < 1

def term (f : Series) (z : ℂ) (n : ℕ) :=
  embed (PowerSeries.coeff n f) * z ^ n

def Converges (f : Series) :=
  ∀ z : ℂ, ‖z‖ < 1 → Summable (fun n => ‖term f z n‖)

def Represents (f : Series) (N D : K[X]) :=
  D.eval 0 ≠ 0 ∧ (D : Series) * f = (N : Series)

def Cyclotomic (D : K[X]) :=
  ∀ w : ℂ, D.eval₂ embed w = 0 → ∃ m : ℕ, 0 < m ∧ w ^ m = 1

def AllowedRHS (R : Series) :=
  PowerSeries.constantCoeff R = 0 ∧ ∃ N D, Represents R N D ∧ Cyclotomic D

abbrev Alphabet := Finset ℕ
def PrimeSet (S : Alphabet) := ∀ p ∈ S, Nat.Prime p
def index (S : Alphabet) (a : S →₀ ℕ) := ∏ p : S, p.val ^ a p

def V (d : ℕ) (f : Series) : Series :=
  PowerSeries.mk fun n => if d ∣ n then PowerSeries.coeff (n / d) f else 0

def applyOp (S : Alphabet) (P : MvPolynomial S K) (f : Series) : Series :=
  ∑ a ∈ P.support, P.coeff a • V (index S a) f

def SolutionOn (S : Alphabet) (f : Series) :=
  PrimeSet S ∧ PowerSeries.constantCoeff f = 0 ∧
  ∃ P : MvPolynomial S K, P ≠ 0 ∧ AllowedRHS (applyOp S P f)

def rational : Submodule K Series where
  carrier := {f | ∃ N D, Represents f N D}
  zero_mem' := ⟨0,1,by simp [Represents]⟩
  add_mem' := by
    rintro f g ⟨N,D,hD,hf⟩ ⟨M,E,hE,hg⟩
    refine ⟨E*N+D*M,D*E,by rw [eval_mul]; exact mul_ne_zero hD hE,?_⟩
    rw [coe_mul,mul_add,coe_add,coe_mul,coe_mul,← hf,← hg]
    ring
  smul_mem' := by
    rintro c f ⟨N,D,hD,hf⟩
    refine ⟨C c*N,D,hD,?_⟩
    rw [PowerSeries.smul_eq_C_mul,coe_mul,coe_C,← hf]
    ring

abbrev Classes := Series ⧸ rational
def cl : Series →ₗ[K] Classes := rational.mkQ

variable {ι : Type} [Fintype ι]

def classRank (f : ι → Series) :=
  Module.finrank K (Submodule.span K (Set.range (cl ∘ f)))

def RegularValue (f : Series) (α k : K) :=
  ∃ N D, Represents f N D ∧ D.eval α ≠ 0 ∧ N.eval α = k * D.eval α

def affine (c : ι → K) (k : K) : MvPolynomial ι K :=
  (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i) - MvPolynomial.C k

def generators (f : ι → Series) (α : K) : Set (MvPolynomial ι K) :=
  {p | ∃ (c : ι → K) (k : K), RegularValue (∑ i, c i • f i) α k ∧ p = affine c k}

def Values (f : ι → Series) (α : K) (y : ι → ℂ) :=
  ∀ i, HasSum (term (f i) (embed α)) (y i)

def RankAndIdeal (f : ι → Series) (α : K) (y : ι → ℂ) :=
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = (classRank f : Cardinal) ∧
  RingHom.ker (MvPolynomial.aeval y : MvPolynomial ι K →ₐ[K] ℂ).toRingHom =
    Ideal.span (generators f α)

def Specializes (f : ι → Series) (α : K) :=
  (∀ i, Converges (f i)) ∧ ∃ y, Values f α y ∧ RankAndIdeal f α y

def AtPoint (S : Alphabet) (α : K) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn S (f i)) → Specializes f α

def TwoPrimes :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ α, InDisc α → AtPoint {p,q} α

def Reciprocal :=
  ∀ S : Alphabet, PrimeSet S → ∀ b : ℕ, 2 ≤ b → AtPoint S (1 / (b : K))

def TheoremA := TwoPrimes ∧ Reciprocal

def IndependentAt (S : Alphabet) (α : K) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn S (f i)) →
    LinearIndependent K (cl ∘ f) → ∀ y, Values f α y → AlgebraicIndependent K y

def Pascal (G : Series) :=
  PowerSeries.constantCoeff G = 0 ∧ G - V 2 G - V 3 G = PowerSeries.X

def PascalPair :=
  ∀ G, Pascal G → ∃ y : Fin 2 → ℂ,
    HasSum (term G (2/3)) (y 0) ∧ HasSum (term G (4/9)) (y 1) ∧ AlgebraicIndependent K y

def PascalRectangles :=
  ∀ G, Pascal G → ∀ α, InDisc α → ∀ m n : ℕ, 0 < m → 0 < n →
    ∃ y : Fin m × Fin n → ℂ,
      (∀ i j, HasSum (term G (embed α ^ (2^i.val * 3^j.val))) (y (i,j))) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = ((m+n-1 : ℕ) : Cardinal)
end ArticleI
