import RecoveryGrid
import Mahler

/-! A.2 from pre-evaluation labelled expansions. The only place using
independence of the ray values is nonvanishing of the fixed tensor entry. -/
noncomputable section
namespace ArticleI.Grid
open Finset MvPolynomial
open scoped Classical
variable {J : Type} {g : J → Series} {z : J → ℂ} {rays : Set J}

/-- The numbers of slots and the nonzero rational polynomial in ray
variables are fixed before the radius. The other label sets can vary. -/
def grids (g : J → Series) (z : J → ℂ) (rays : Set J) :=
  ∀ P : MvPolynomial J ℚ, P ≠ 0 → ¬ (P.vars : Set J) ⊆ rays →
    ∃ (S U : Type) (_ : Fintype S) (_ : Fintype U) (key : S → U)
      (G : (S → U) → MvPolynomial rays ℚ), G key ≠ 0 ∧
      ∃ k : ℕ, ∀ N : ℕ, ∃ w ≥ N, ∃ (T B H : Type) (_ : Fintype T) (_ : Fintype B)
        (_ : Fintype H), Nonempty (Data S T U B H g z P k w
          (fun j u => aeval (u ∘ (Subtype.val : rays → J)) (G j)) key)

theorem supply (ai : AlgebraicIndependent ℚ (z ∘ (Subtype.val : rays → J)))
    (make : grids g z rays) : sampleSupply g z rays := by
  intro P nz mixed
  obtain ⟨S,U,fs,fu,key,G,nonzero,k,many⟩ := make P nz mixed
  let F : (S → U) → ℂ := fun j => aeval (z ∘ (Subtype.val : rays → J)) (G j)
  have fn : F key ≠ 0 := fun h => nonzero (algebraicIndependent_iff.mp ai _ h)
  let c := (F key)⁻¹
  obtain ⟨m,hm⟩ := exists_nat_gt ‖c‖
  let e := k*Fintype.card S+k*Fintype.card S
  refine ⟨1+e+k,fun N => ?_⟩
  obtain ⟨w,hw,T,B,H,ft,fb,fh,⟨d⟩⟩ := many (N+m+1)
  have one : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have cb : ‖c‖ ≤ (w:ℝ) := hm.le.trans (by exact_mod_cast (show m ≤ w by omega))
  have hk : k ≤ 1+e+k := by omega
  refine ⟨w,by omega,(S → T) × (S → B),inferInstance,
    fun p => raise (d.a p.1 p.2) one hk, fun p => c * weights d p,?_,?_⟩
  · simp only [norm_mul,← mul_sum]
    refine le_trans (mul_le_mul cb (totalCost d) (by positivity) (by positivity)) ?_
    change (w:ℝ) * (w:ℝ)^e ≤ _
    rw [pow_add _ (1+e),pow_add _ 1,pow_one]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)
  change 1 ≤ ‖∑ p, c * weights d p * (d.a p.1 p.2).value‖
  simp only [mul_assoc,← mul_sum,recover]
  change 1 ≤ ‖(F key)⁻¹ * F key‖
  rw [inv_mul_cancel₀ fn,norm_one]

def separatedGrids :=
  ∀ (S : Alphabet), PrimeSet S → 3 ≤ S.card → ∀ b : ℕ, 2 ≤ b →
  ∀ (D : MvPolynomial S ℚ), MvPolynomial.constantCoeff (rationalOp D) = 1 →
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] (x : X → Series) (y : Y → Series),
    (∀ i, atomSolution D (x i)) → LinearIndependent K (rayClass ∘ x) →
    (∀ j, y j ∈ rayFamily) → LinearIndependent K (cl ∘ y) →
    ∀ z, Values (Sum.elim x y) (1/(b:K)) z →
      grids (Sum.elim x y) z (Set.range Sum.inr)

theorem separated (make : separatedGrids) : separatedSamples := by
  intro S hs large b hb D unit X Y fx fy ne x y sol li ray ly z val ai
  exact supply ai (make S hs large b hb D unit X Y x y sol li ray ly z val)

theorem reciprocal (ray : rayInput) (make : separatedGrids) : Reciprocal :=
  MixedBaseMahler.reciprocalConditional ray (separated make)

theorem both (ray : rayInput) (make : separatedGrids) : TheoremA :=
  ⟨MixedBaseMahler.twoPrimes,reciprocal ray make⟩

end ArticleI.Grid
