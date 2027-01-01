import Exact.Operators
import Exact.WindowTail
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! Transfer from a spanning auxiliary list. Rational offsets are evaluated
by regularity, and the substitution has a polynomial left inverse. -/
noncomputable section
namespace ArticleI
open MvPolynomial
open scoped Classical
variable {I J : Type} [Fintype J] {α : K} {f : I → Series} {g : J → Series}
variable {y : I → ℂ} {z : J → ℂ}

theorem auxiliarySpan (vals : Values f α y) (aux : Values g α z)
    (li : LinearIndependent K (cl ∘ f))
    (inside : ∀ i, cl (f i) ∈ Submodule.span K (Set.range (cl ∘ g)))
    (ind : AlgebraicIndependent ℚ z) : AlgebraicIndependent K y := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (inside i)
  have ex (i : I) : ∃ k : K, y i - (∑ j, embed (c i j) * z j) = embed k := by
    have r : f i - ∑ j, c i j • g j ∈ rational := by
      apply (Submodule.Quotient.mk_eq_zero rational).mp
      change cl _ = 0
      rw [map_sub,map_sum,sub_eq_zero]
      simpa only [map_smul,Function.comp_apply] using (hc i).symm
    have v := seriesSub (vals i) (linearSum aux (c i))
    obtain ⟨k,h⟩ := regularAt r v
    exact ⟨k,regularSum h v⟩
  choose k hk using ex
  let B := Module.Basis.span li
  let F := B.constr K (fun i => (X i - C (k i) : MvPolynomial I K))
  obtain ⟨G,eq⟩ := F.exists_extend
  have act (i : I) : G (cl (f i)) = X i - C (k i) := by
    have m := DFunLike.congr_fun eq (B i)
    rw [LinearMap.comp_apply,show F (B i) = _ from Module.Basis.constr_basis B K _ i] at m
    simpa [B] using m
  let u (i : I) : MvPolynomial J K := C (k i) + ∑ j, C (c i j)*X j
  let v (j : J) := G (cl (g j))
  have undo : (aeval v).comp (aeval u) = AlgHom.id K (MvPolynomial I K) := by
    apply algHom_ext
    intro i
    have m := congrArg G (hc i)
    simp only [map_sum,map_smul,Function.comp_apply,act,smul_eq_C_mul] at m
    simp only [AlgHom.comp_apply,aeval_X,u,map_add,map_sum,map_mul,aeval_C,
      algebraMap_eq,v,AlgHom.id_apply]
    rw [m,add_sub_cancel]
  have eval : (aeval z).comp (aeval u) = aeval y := by
    apply algHom_ext
    intro i
    simp only [AlgHom.comp_apply,aeval_X,u,map_add,map_sum,map_mul,aeval_C]
    exact (sub_eq_iff_eq_add.mp (hk i)).symm
  apply algebraicIndependent_iff.mpr
  intro P van
  rw [← eval,AlgHom.comp_apply] at van
  have zero := algebraicIndependent_iff.mp ind.algebraicClosure _ van
  have m := DFunLike.congr_fun undo P
  rw [AlgHom.comp_apply,zero,map_zero,AlgHom.id_apply] at m
  exact m.symm

theorem pairSubalphabet {p q : ℕ} (h : AtPoint {p,q} α)
    (hp : p.Prime) (hq : q.Prime) {S : Alphabet} (sub : S ⊆ {p,q}) : AtPoint S α := by
  intro ι _ v hv
  have t : PrimeSet {p,q} := by
    intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
  apply h ι v
  intro i
  obtain ⟨s,a,P,nz,r⟩ := hv i
  exact ⟨t,a,widen sub P,widenNe sub nz,by rw [widenAction s t sub P a];exact r⟩
end ArticleI
