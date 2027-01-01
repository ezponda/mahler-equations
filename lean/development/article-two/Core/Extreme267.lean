import Core.Terminal266
noncomputable section
namespace II267
open II266 Algebra Set
variable {K E : Type} [Field K] [Field E] [Algebra K E] {q : ℕ}

theorem triangular (x : ℕ → E)
    (sep : ∀ i H : ℕ, i ≤ H → ∃ (y : lab q → E) (p : lab q),
      AlgebraicIndependent K y ∧
      ∀ S : Subalgebra K E, (∀ a, a ≠ p → y a ∈ S) →
        (x i ∈ S → y p ∈ S) ∧ (∀ r, i < r → r ≤ H → x r ∈ S)) :
    AlgebraicIndependent K x := by
  classical
  apply algebraicIndependent_of_finite_type
  intro t ht
  change AlgebraicIndepOn K x t
  have lemmaAux (t : Set ℕ) (ht : t.Finite) (i : ℕ) (low : ∀ r ∈ t, i < r) :
      Transcendental (adjoin K (x '' t)) (x i) := by
    obtain ⟨H,hH⟩ := (ht.insert i).bddAbove
    obtain ⟨y,p,ai,sep'⟩ := sep i H (hH (mem_insert i t))
    let U := y '' {a | a ≠ p}
    let V := insert (x i) U
    have contain (S : Subalgebra K E) (h : U ⊆ S) : ∀ a, a ≠ p → y a ∈ S :=
      fun a ne => h ⟨a,ne,rfl⟩
    intro alg
    have key : IsAlgebraic (adjoin K U) (x i) := by
      apply IsAlgebraic.adjoin_of_forall_isAlgebraic _ alg
      rintro _ ⟨⟨r,hr,rfl⟩,_⟩
      have m := (sep' _ (contain (adjoin K U) subset_adjoin)).2 r (low r hr)
        (hH (mem_insert_of_mem _ hr))
      exact isAlgebraic_algebraMap (⟨_,m⟩ : adjoin K U)
    have m := (sep' _ (contain (adjoin K V) (fun _ hu => subset_adjoin
      (mem_insert_of_mem _ hu)))).1 (subset_adjoin (mem_insert _ _))
    apply ai.transcendental_adjoin (s:={a | a ≠ p}) (by simp) (i:=p)
    apply IsAlgebraic.adjoin_of_forall_isAlgebraic _
      (show IsAlgebraic (adjoin K V) (y p) from isAlgebraic_algebraMap (⟨_,m⟩ : adjoin K V))
    rintro z ⟨hz,hn⟩
    obtain rfl := (mem_insert_iff.mp hz).resolve_right hn
    exact key
  suffices ∀ u : Finset ℕ, AlgebraicIndepOn K x (↑u : Set ℕ) by simpa using this ht.toFinset
  intro u
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    by_cases ne : u.Nonempty
    · let i := u.min' ne
      have hi : i ∈ u := u.min'_mem ne
      have small := ih (u.erase i) (Finset.erase_ssubset hi)
      rw [← Finset.insert_erase hi,Finset.coe_insert,AlgebraicIndepOn.insert_iff (by simp)]
      refine ⟨small,lemmaAux _ (Finset.finite_toSet _) i ?_⟩
      intro r hr
      obtain ⟨h,m⟩ := Finset.mem_erase.mp hr
      exact lt_of_le_of_ne (Finset.min'_le _ _ m) (Ne.symm h)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.coe_empty]
      exact algebraicIndependent_empty_type
end II267
