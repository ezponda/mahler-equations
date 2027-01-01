import RayConstantMatrix
import Exact.Rational

/-! The formal companion system evaluated on the prescribed complex
orbit, with sums and regular rational values at every iterate. -/
namespace ArticleI.Manuscript
open Finset Polynomial
open scoped BigOperators

/-- An absolutely convergent formal system gives the inhomogeneous
value equations on the original orbit. The value families retain
HasSum, and the forcing term is evaluated with a regular denominator. -/
theorem rayValuesOnOrbit {J : Type} [Fintype J] {q : ℕ} (hq : 2 ≤ q)
    (x R : J → Series) (A : Matrix J J K)
    (convergesX : ∀ i, Converges (x i)) (rhs : ∀ i, AllowedRHS (R i))
    (equations : ∀ i, x i = R i + ∑ j, A i j • V q (x j))
    (α : K) (inside : InDisc α) :
    ∃ y : ℕ → J → ℂ,
      (∀ t, Values x (α^(q^t)) (y t)) ∧
      ∀ t i, ∃ k : K, RegularValue (R i) (α^(q^t)) k ∧
        y t i = embed k + ∑ j, embed (A i j) * y (t+1) j := by
  let β (t : ℕ) := α^(q^t)
  have size (t : ℕ) : ‖embed (β t)‖ < 1 := by
    change ‖embed (α^(q^t))‖ < 1
    rw [map_pow,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) inside.2 (pow_ne_zero _ (by omega))
  let y (t : ℕ) (i : J) := ∑' j, term (x i) (embed (β t)) j
  have values (t : ℕ) : Values x (β t) (y t) := fun i =>
    (convergesX i _ (size t)).of_norm.hasSum
  refine ⟨y,values,?_⟩
  intro t i
  have raw : HasSum (term (R i) (embed (β t))) (∑' j, term (R i) (embed (β t)) j) :=
    ((rhsConverges (rhs i)) _ (size t)).of_norm.hasSum
  obtain ⟨_,N,D,repr,cyclotomic⟩ := rhs i
  have regular : D.eval (β t) ≠ 0 := by
    intro z
    have nd := rayOrbitNoPoles q hq α inside D cyclotomic t
    apply nd
    rw [← map_pow, ← eval_map, eval_map_apply]
    change embed (D.eval (β t)) = 0
    rw [z,map_zero]
  let k := N.eval (β t) / D.eval (β t)
  have regValue : RegularValue (R i) (β t) k :=
    ⟨N,D,repr,regular,(div_mul_cancel₀ _ regular).symm⟩
  have forcing : HasSum (term (R i) (embed (β t))) (embed k) := by
    have read := regularSum regValue raw
    rwa [read] at raw
  have iterate : (embed (β t))^q = embed (β (t+1)) := by
    dsimp [β]
    rw [← pow_mul,pow_succ]
  have dilated : Values (fun j => V q (x j)) (β t) (y (t+1)) := by
    intro j
    apply (Vsum (show 0 < q by omega)).mpr
    rw [iterate]
    exact values (t+1) j
  have lin := linearSum dilated (A i)
  have valueSum := forcing.add lin
  have readAdd (m : ℕ) :
      term (R i) (embed (β t)) m + term (∑ j, A i j • V q (x j)) (embed (β t)) m =
        term (R i + ∑ j, A i j • V q (x j)) (embed (β t)) m := by
    simp [term,map_add,add_mul]
  have whole : HasSum (term (x i) (embed (β t)))
      (embed k + ∑ j, embed (A i j) * y (t+1) j) := by
    rw [equations i]
    have same : term (R i + ∑ j, A i j • V q (x j)) (embed (β t)) =
        fun m => term (R i) (embed (β t)) m +
          term (∑ j, A i j • V q (x j)) (embed (β t)) m :=
      funext fun m => (readAdd m).symm
    rw [same]
    exact valueSum
  exact ⟨k,regValue,(values t i).unique whole⟩

end ArticleI.Manuscript
