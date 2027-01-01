import ArticleOne.BEffective
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D l : ℕ} {e : S → ℕ} {I : Type} [Fintype I]

theorem band_fin (a : I → Weight S M b D) (hs : Bases S)
    (norm : Normal S M e) (ind : Independent (fun i => (a i).seq))
    (hl : 0 < l) (t : List S)
    (p : ∀ i, Periodic (chain D l (a i).seq t)) (N : ℕ) :
    ∃ (k : ℕ) (v : Fin k → Weight S (modulus S M (factor D l t*N)) b D),
      k ≤ Fintype.card I * (band S N (factor D l t)).card ∧
      Independent (fun j => (v j).seq) ∧
      (∀ j, ∃ i, ∃ r ∈ band S N (factor D l t), (v j).seq = liftSeq r (a i).seq) ∧
      ∀ m, generated S m → m < N → ∃ A : I → Fin k → K, LinearIndependent K A ∧
        ∀ i, HasPeriod (modulus S M (factor D l t*N))
          (fun n => liftSeq m (a i).seq n - ∑ j, A i j * (v j).seq n) := by
  obtain ⟨J,fin,v,card,li,src,rows⟩ := band_presentation a hs norm ind hl t p N
  let E := (Fintype.equivFin J).symm
  refine ⟨_,v ∘ E,card,(quotient_indep _).mp (((quotient_indep v).mpr li).comp E E.injective),
    fun j => src (E j),?_⟩
  intro m pm small
  obtain ⟨A,hA,h⟩ := rows m pm small
  refine ⟨fun i j => A i (E j),?_,?_⟩
  · rw [Fintype.linearIndependent_iff] at hA ⊢
    intro c z
    apply hA c
    funext j
    obtain ⟨r,rfl⟩ := E.surjective j
    simpa using congrFun z r
  intro i
  have H (n : ℕ) : ∑ j, A i (E j) * ((v ∘ E) j).seq n = ∑ j, A i j * (v j).seq n :=
    Equiv.sum_comp E (fun j => A i j * (v j).seq n)
  simp_rw [H]
  exact h i
end I6B
