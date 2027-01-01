import ArticleOne.I4DescensoTx
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
namespace I4Descenso
open Finset MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [Nonempty I] {D N : ℕ}

theorem words (slots : Fin D ↪ Fin N) (P : MP I) (deg : P.totalDegree ≤ D) :
    ∃ (s : (I →₀ ℕ) → Slots N) (v : (I →₀ ℕ) → Fin N → I),
      (∀ a, s a ⊆ univ.map slots) ∧
      P = ∑ a ∈ P.support, P.coeff a • word (s a) (v a) := by
  have one (a : I →₀ ℕ) : ∃ (t : Slots N) (v : Fin N → I), t ⊆ univ.map slots ∧
      (a ∈ P.support → monomial a (P.coeff a) = P.coeff a • word t v) := by
    by_cases h : a ∈ P.support
    · let A := Σ i : I, Fin (a i)
      have card : Fintype.card A ≤ Fintype.card (Fin D) := by
        have le : a.degree ≤ D := (le_totalDegree h).trans deg
        simpa [A,Fintype.card_sigma,Finsupp.degree_eq_sum] using le
      let g : A ↪ Fin D := Function.Embedding.nonempty_of_card_le card |>.some
      let e := g.trans slots
      let v := Function.extend e (fun x : A => x.1) (fun _ => Classical.arbitrary I)
      refine ⟨univ.map e,v,?_,?_⟩
      · intro k hk
        obtain ⟨x,_,rfl⟩ := mem_map.mp hk
        exact mem_map.mpr ⟨g x,mem_univ _,rfl⟩
      intro _
      rw [monomial_eq,smul_eq_C_mul,word,prod_map]
      congr 1
      have ve (x : A) : v (e x) = x.1 := e.injective.extend_apply _ _ _
      simp only [ve]
      rw [Fintype.prod_sigma]
      simp only [prod_const,card_univ,Fintype.card_fin]
      exact Finsupp.prod_fintype _ _ (by simp)
    exact ⟨∅,fun _ => Classical.arbitrary I,empty_subset _,fun z => (h z).elim⟩
  choose t v ht using one
  exact ⟨t,v,fun a => (ht a).1,P.as_sum.trans (sum_congr rfl fun a ha => (ht a).2 ha)⟩
end
end I4Descenso
