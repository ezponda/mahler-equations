import CandidateII.Mixed.Chart

/-!
# The chart of a list of Witt columns

`colChart`: for any `II150.Columns` (whole Witt columns with their sites), a full row rank matrix `A`
expressing the given series through the ghost components of the columns, and a finite system for the
reduced coordinates, the family has a chart. The substitution is the integral ghost substitution
(stable `II150.ghostVar`), triangular with diagonal entries `ℓ^s`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II150 II151 II156 MvPolynomial

section
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] {j : K →+* L} {I : Type} {G : I → Type} {C : Type} [Field C]
  [Algebra (ZMod l) C] {q : ℕ}

/-- The chart of a family expressed through whole Witt columns. -/
def colChart (hq : q ≠ 0) (s : Columns l j G) {m : ℕ} (Z : Fin m → PowerSeries K)
    (A : Matrix (Fin m) (Fin s.dim) K) (onto : Function.Surjective A.mulVec)
    (evaluation : ∀ k, Z k = ∑ i, PowerSeries.C (A k i) *
      PowerSeries.expand (l ^ (s.index i).2.val) (pow_ne_zero _ hp.out.ne_zero)
        (PowerSeries.map (II119.base l j).subtype (argument s (s.index i).1)))
    (N : ℕ) (len : ∀ i, s.len i ≤ N + 1) (r : LocalRows C s.dim) (b : ℕ)
    (bound : ∀ i, (r.d i).natDegree ≤ b ∧ (r.p i).totalDegree ≤ b)
    (eq : ∀ i, algebraMap (Polynomial C) (PowerSeries C) (r.d i) * reduced C s i =
      germ (fun k => PowerSeries.expand q hq (reduced C s k)) (r.p i))
    (int : ∀ k, IsIntegral (II161.out r.coords) (X k : MvPolynomial (Fin s.dim) (RatFunc C))) :
    Chart l j C q hq Z (l ^ N) b where
  n := s.dim
  y := lifted s
  v := fun k => ghostPull s A (X (some k))
  agrees := fun k => (II153.agrees s A Z evaluation (X (some k))).trans (aeval_X _ _)
  reach := by
    intro x z
    obtain ⟨y, hy⟩ := onto z
    obtain ⟨o, ho, h⟩ := II153.ontoGhost s y x
    refine ⟨o, ho, fun k => ?_⟩
    rw [ghostPull, bind₁_X_right]
    change eval o (∑ i, MvPolynomial.C (A k i) * ghostVar s i) = _
    simp only [map_sum, map_mul, eval_C, h]
    exact congrFun hy k
  deg := fun k => (II153.degreePull s A N 1 len (X (some k)) (totalDegree_X _).le).trans_eq (mul_one _)
  r := r
  bound := bound
  eq := eq
  int := int

end

end CandidateII.Mixed
