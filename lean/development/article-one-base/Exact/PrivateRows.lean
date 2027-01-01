import Exact.FixedOutside
import Exact.IndependentRotations

/-! The two private lists used in the minor descent of Section 7.4. -/
noncomputable section
namespace ArticleI
variable {p k : ℕ} {S : Alphabet} {ι : Type} [Fintype ι] {f : ι → Series}

def privateRows (g : Fin (k+1) → Rot p) (f : ι → Series)
    (u : Fin (k+1) × ι) := rotate (g u.1) (f u.2)

def privateDifferences (g : Fin (k+1) → Rot p) (f : ι → Series)
    (u : Fin k × ι) := increment (f u.2) (g u.1.succ)

theorem privateIndependent (hp : p.Prime) (hs : PrimeSet S)
    (hf : ∀ i, SolutionOn S (f i)) (li : LinearIndependent K (mobile p ∘ f)) (k : ℕ) :
    ∃ g : Fin (k+1) → Rot p, g 0 = 1 ∧
      LinearIndependent K (mobile p ∘ privateRows g f) := by
  obtain ⟨gs,⟨j,hj⟩,free⟩ := independentRotations hp hs hf k
  let e := Equiv.swap (0 : Fin (k+1)) j
  have l : LinearIndependent K (mobile p ∘ privateRows gs f) := by
    rw [Fintype.linearIndependent_iff]
    intro c h
    have mem : (∑ j, rotate (gs j) (∑ i, c (j,i) • f i)) ∈ fixedMod p := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change mobile p _ = 0
      rw [Fintype.sum_prod_type] at h
      simpa only [map_sum,map_smul,Function.comp_apply,privateRows] using h
    rintro ⟨j,i⟩
    have m : mobile p (∑ i, c (j,i) • f i) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (free (fun j i => c (j,i)) mem j)
    exact Fintype.linearIndependent_iff.mp li (fun i => c (j,i))
      (by simpa only [map_sum,map_smul,Function.comp_apply] using m) i
  exact ⟨gs ∘ e,by simp [e,hj],l.comp (e.prodCongr (Equiv.refl ι))
    (e.prodCongr (Equiv.refl ι)).injective⟩

theorem privateDifferenceIndependent {g : Fin (k+1) → Rot p} (h : g 0 = 1)
    (li : LinearIndependent K (mobile p ∘ privateRows g f)) :
    LinearIndependent K (mobile p ∘ privateDifferences g f) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let a : Fin (k+1) → ι → K := Fin.cons (fun i => -∑ j, c (j,i)) (fun j i => c (j,i))
  have z : ∑ u : Fin (k+1) × ι, a u.1 u.2 • (mobile p ∘ privateRows g f) u = 0 := by
    rw [Fintype.sum_prod_type,Fin.sum_univ_succ]
    simp only [a,Fin.cons_zero,Fin.cons_succ,Function.comp_apply,privateRows,h,rotateOne,
      neg_smul,Finset.sum_smul,Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f:=fun i j => c (j,i) • mobile p (f i)),add_comm,← sub_eq_add_neg]
    rw [Fintype.sum_prod_type] at hc
    simpa only [Function.comp_apply,privateDifferences,increment,map_sub,smul_sub,
      Finset.sum_sub_distrib] using hc
  rintro ⟨j,i⟩
  simpa [a] using Fintype.linearIndependent_iff.mp li _ z (j.succ,i)

theorem privateDescent (hp : p.Prime) (hs : PrimeSet S) (hf : ∀ i, SolutionOn S (f i))
    (li : LinearIndependent K (mobile p ∘ f)) (k : ℕ) :
    ∃ g : Fin (k+1) → Rot p, g 0 = 1 ∧
      (∀ u, SolutionOn S (privateRows g f u)) ∧
      LinearIndependent K (mobile p ∘ privateRows g f) ∧
      (∀ u, SolutionOn (S.erase p) (privateDifferences g f u)) ∧
      LinearIndependent K (mobile p ∘ privateDifferences g f) := by
  obtain ⟨g,e,l⟩ := privateIndependent hp hs hf li k
  exact ⟨g,e,fun u => rotatedSolution hp (hf _) _,l,fun u => dropPrime hp (hf _) _,
    privateDifferenceIndependent e l⟩
end ArticleI
