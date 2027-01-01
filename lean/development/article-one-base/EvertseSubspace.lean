import EvertseLocalProduct
import ZeroSumCoordinates

/-! The first subspace reduction of Evertse's primitive tuple problem.
The rational p-adic subspace theorem is stated as an explicit input. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

/-- The product of absolute values of a basis of rational forms at each
of the archimedean and indicated finite places. -/
noncomputable def rationalFormsProduct {n : ℕ} (S : Alphabet)
    (infinite : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (finite : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
    (x : Fin n → ℤ) : ℝ :=
  (∏ i : Fin n, |(infinite (fun j => (x j : ℚ)) i : ℝ)|) *
    (∏ p : S, ∏ i : Fin n, (padicNorm p.val (finite p (fun j => (x j : ℚ)) i) : ℝ))

/-- The rational-coefficient case of the p-adic subspace theorem for
integer vectors. Each linear equivalence supplies the independent forms
at its place, and the height on the right is the maximum coordinate.
The dimension restriction allows finitely many exceptional vectors of
bounded height to be covered by their proper lines. -/
def RationalPadicSubspaceTheorem : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (S : Alphabet), PrimeSet S →
    ∀ (infinite : (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
      (finite : S → (Fin n → ℚ) ≃ₗ[ℚ] (Fin n → ℚ))
      (ε : ℝ), 0 < ε →
    ∃ (W : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ U ∈ W, U ≠ ⊤) ∧
        ∀ x : Fin n → ℤ, x ≠ 0 →
          rationalFormsProduct S infinite finite x < (minimalTupleHeight x : ℝ)^(-ε) →
          ∃ U ∈ W, (fun j => (x j : ℚ)) ∈ U

/-- The forms in the reference chart have the same local product as
the omitted-coordinate expression on the original zero-sum tuple. -/
theorem formsProductOnZeroSum {n : ℕ} (S : Alphabet) (z : Fin (n+1) → ℤ)
    (zero : ∑ i, z i = 0) (a : Fin (n+1)) (b : S → Fin (n+1)) :
    rationalFormsProduct S (omittedCoordinateForms a) (fun p => omittedCoordinateForms (b p))
      (fun j => z j.castSucc) = omittedLocalProduct S z a b := by
  let x : zeroSumTuples n := ⟨fun i => (z i : ℚ), by
    change (∑ i, (z i : ℚ)) = 0
    exact_mod_cast zero⟩
  have act (c : Fin (n+1)) (i : Fin n) :
      omittedCoordinateForms c (fun j => (z j.castSucc : ℚ)) i = (z (c.succAbove i) : ℚ) :=
    omittedCoordinateForms_apply c x i
  simp only [rationalFormsProduct, omittedLocalProduct, act]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]

/-- Fix the alphabet, number of labels and exponent before applying
the subspace theorem. A union over all possible omitted coordinates
gives one finite covering by proper subspaces, independent of the tuple.
The reference coordinates delete the final entry. -/
theorem primitiveTuplesSubspaceCover (subspace : RationalPadicSubspaceTheorem)
    {n : ℕ} (hn : 2 ≤ n) (S : Alphabet) (hs : PrimeSet S) (θ : ℝ) (θlt : θ < 1) :
    ∃ (W : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ U ∈ W, U ≠ ⊤) ∧
      ∀ z : Fin (n+1) → ℤ, (∀ i, z i ≠ 0) → (∑ i, z i = 0) →
        (∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) →
        1 < minimalTupleHeight z →
        ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) ≤
          (minimalTupleHeight z : ℝ)^θ →
        ∃ U ∈ W, (fun j : Fin n => (z j.castSucc : ℚ)) ∈ U := by
  classical
  let Profile := Fin (n+1) × (S → Fin (n+1))
  let ε := (1-θ)/2
  have ep : 0 < ε := by dsimp [ε]; linarith
  choose W proper cover using fun p : Profile =>
    subspace n hn S hs (omittedCoordinateForms p.1) (fun v => omittedCoordinateForms (p.2 v)) ε ep
  refine ⟨univ.biUnion W,?_,?_⟩
  · intro U hU
    obtain ⟨p,_,hp⟩ := mem_biUnion.mp hU
    exact proper p U hp
  · intro z nz zero primitive large mass
    obtain ⟨a,b,localBound⟩ := primitiveLocalProduct S hs θ θlt z nz primitive large mass
    let x (j : Fin n) := z j.castSucc
    have xnz : x ≠ 0 := by
      intro hx
      let j : Fin n := ⟨0,by omega⟩
      exact nz j.castSucc (congrFun hx j)
    have hheight : minimalTupleHeight x ≤ minimalTupleHeight z := by
      unfold minimalTupleHeight
      apply Finset.sup_le
      intro j _
      exact le_sup (f := fun i => (z i).natAbs) (mem_univ j.castSucc)
    have hp : 0 < minimalTupleHeight x := by
      let j : Fin n := ⟨0,by omega⟩
      exact (Int.natAbs_pos.mpr (nz j.castSucc)).trans_le
        (le_sup (s := univ) (f := fun i => (x i).natAbs) (mem_univ j))
    have weaken : (minimalTupleHeight z : ℝ)^(-ε) ≤ (minimalTupleHeight x : ℝ)^(-ε) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp) (by exact_mod_cast hheight) (by linarith)
    have inequality : rationalFormsProduct S (omittedCoordinateForms a)
        (fun v => omittedCoordinateForms (b v)) x < (minimalTupleHeight x : ℝ)^(-ε) := by
      rw [formsProductOnZeroSum S z zero]
      have bound : omittedLocalProduct S z a b < (minimalTupleHeight z : ℝ)^(-ε) := by
        simpa only [ε, neg_div] using localBound
      exact bound.trans_le weaken
    obtain ⟨U,hU,inside⟩ := cover (a,b) x xnz inequality
    exact ⟨U,mem_biUnion.mpr ⟨(a,b),mem_univ _,hU⟩,inside⟩

end ArticleI.Manuscript
