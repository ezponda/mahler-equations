import ArticleOne.BChainSpan
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {D l : ℕ} {I : Type} [Fintype I]

def band (S : Alphabet) (N c : ℕ) :=
  (Finset.range (c*N)).filter fun j => generated S j ∧ N ≤ j

theorem band_basis (hs : Bases S) (hl : 0 < l) (t : List S)
    (u : I → ℕ → K) (ind : Independent u) (p : ∀ i, Periodic (chain D l (u i) t)) (N : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (a : J → I × ↥(band S N (factor D l t))),
      Function.Injective a ∧
      LinearIndependent K (fun j => dilClass (u (a j).1) (a j).2.val) ∧
      ∀ m, generated S m → m < N → ∃ A : I → J → K, LinearIndependent K A ∧
        ∀ i, ∑ j, A i j • dilClass (u (a j).1) (a j).2.val = dilClass (u i) m := by
  let f := fun x : I × ↥(band S N (factor D l t)) => dilClass (u x.1) x.2.val
  obtain ⟨J,a,inj,span,li⟩ := exists_linearIndependent' K f
  let _ : Fintype J := Fintype.ofInjective a inj
  refine ⟨J,inferInstance,a,inj,li,?_⟩
  intro m pm small
  have E (i : I) : dilClass (u i) m ∈ Submodule.span K (Set.range (f ∘ a)) := by
    rw [span]
    refine (Submodule.span_mono ?_) (reduce_band hs hl t (u i) (p i) N m pm small)
    rintro _ ⟨j,⟨pj,lo,hi⟩,rfl⟩
    exact ⟨(i,⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,pj,lo⟩⟩),rfl⟩
  choose A H using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (E i)
  refine ⟨A,?_,H⟩
  have hm : 0 < m := by obtain ⟨v,rfl⟩ := pm; exact dil_pos hs v
  rw [Fintype.linearIndependent_iff]
  intro c z
  apply lift_independent ind hm c
  change _ ∈ periods
  apply (Submodule.Quotient.mk_eq_zero periods).mp
  have W : (fun n => ∑ i, c i * liftSeq m (u i) n) =
      ∑ i, c i • liftSeq m (u i) := by funext n; simp
  rw [W]
  change periods.mkQ _ = 0
  rw [map_sum]
  simp only [map_smul]
  change ∑ i, c i • dilClass (u i) m = 0
  simp_rw [← H,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  rw [← Finset.sum_smul]
  have Z := congrFun z j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at Z
  rw [Z,zero_smul]
end I6B
