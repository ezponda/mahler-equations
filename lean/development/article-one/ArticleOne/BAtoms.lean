import ArticleOne.BRank
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {I : Type} [Fintype I]

def atom (a : Weight S M b D) (r : Fin M) (τ : S → Fin b)
    (s : ↥(a.A r τ).support) : Weight S M b D :=
  ⟨a.indexPos,a.maskPos,fun j u =>
    if r = j then (if τ = u then monomial s.val 1 else 0) else 0, by
    intro j u
    split
    · split
      · exact (totalDegree_monomial_le _ _).trans
          ((le_totalDegree s.property).trans (a.bound r τ))
      simp
    simp⟩

def Integral (a : Weight S M b D) := ∀ n, ∃ t : ℕ, a.seq n = t

theorem atom_int (a : Weight S M b D) (r : Fin M) (τ : S → Fin b)
    (s : ↥(a.A r τ).support) : Integral (atom a r τ s) := by
  intro n
  unfold Weight.seq
  split
  · exact ⟨0,by simp⟩
  unfold atom
  dsimp only
  split
  · split
    · refine ⟨∏ i ∈ s.val.support, (ν n i) ^ s.val i,?_⟩
      rw [eval_monomial]
      simp [Finsupp.prod]
    exact ⟨0,by simp⟩
  exact ⟨0,by simp⟩

theorem expand_atom (a : Weight S M b D) :
    a.seq = ∑ r : Fin M, ∑ τ : S → Fin b, ∑ s : ↥(a.A r τ).support,
      (a.A r τ).coeff s.val • (atom a r τ s).seq := by
  funext n
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Weight.seq]
  by_cases z : n = 0
  · simp [z]
  let r : Fin M := ⟨n%M,Nat.mod_lt _ a.indexPos⟩
  let τ : S → Fin b := fun g => ⟨ν n g % b,Nat.mod_lt _ a.maskPos⟩
  simp only [ite_eq_right z,atom]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single τ]
    · change eval _ (a.A r τ) = _
      rw [eval_eq]
      rw [← Finset.sum_attach]
      apply Finset.sum_congr (by simp)
      intro s _
      simp [r,τ,eval_monomial,Finsupp.prod]
    · intro u _ ne
      apply Finset.sum_eq_zero
      intro s _
      simp [show u ≠ (fun g : S => (⟨ν n g%b,Nat.mod_lt _ a.maskPos⟩ : Fin b)) from ne]
    simp
  · intro j _ ne
    apply Finset.sum_eq_zero
    intro u _
    apply Finset.sum_eq_zero
    intro s _
    simp [show j ≠ (⟨n%M,Nat.mod_lt _ a.indexPos⟩ : Fin M) from ne]
  simp

abbrev AtomIndex (a : I → Weight S M b D) :=
  Σ i : I, Σ r : Fin M, Σ τ : S → Fin b, ↥((a i).A r τ).support

def atoms (a : I → Weight S M b D) (j : AtomIndex a) :=
  atom (a j.1) j.2.1 j.2.2.1 j.2.2.2

omit [Fintype I] in
theorem atom_span (a : I → Weight S M b D) (i : I) :
    periods.mkQ (a i).seq ∈ Submodule.span K (Set.range fun j => periods.mkQ (atoms a j).seq) := by
  rw [expand_atom (a i),map_sum]
  apply Submodule.sum_mem
  intro r _
  rw [map_sum]
  apply Submodule.sum_mem
  intro τ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro s _
  rw [map_smul]
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨i,r,τ,s⟩,rfl⟩
end I6B
