import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Upper triangularization over an algebraically closed field, in the
row convention for a matrix acting on a list of basis vectors. -/
namespace ArticleI.Manuscript

open Module
open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 5600000

theorem rayTriangularBasis {K V : Type} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : V →ₗ[K] V) (inj : Function.Injective A) (n : ℕ)
    (dimension : Module.finrank K V = n) :
    ∃ (e : Fin n → V) (B : Matrix (Fin n) (Fin n) K),
      LinearIndependent K e ∧ Submodule.span K (Set.range e) = ⊤ ∧
      (∀ i, A (e i) = ∑ j, B i j • e j) ∧ (∀ i j, j < i → B i j = 0) ∧ ∀ i, B i i ≠ 0 := by
  classical
  induction n generalizing V with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i⟩
    · exact linearIndependent_empty_type
    · rw [Set.range_eq_empty _, Submodule.span_empty]
      have zero : Module.finrank K (⊤ : Submodule K V) = 0 := by simpa only [finrank_top] using dimension
      exact (Submodule.finrank_eq_zero.mp zero).symm
  | succ n ih =>
    haveI : Nontrivial V := Module.finrank_pos_iff.mp (by rw [dimension]; exact Nat.succ_pos _)
    obtain ⟨a,μ⟩ := Module.End.exists_eigenvalue A
    obtain ⟨u,hu⟩ := μ.exists_hasEigenvector
    have un : u ≠ 0 := hu.2
    have Au : A u = a • u := (Module.End.mem_eigenspace_iff.mp hu.1)
    have an : a ≠ 0 := by
      intro az
      exact un (inj (by rw [Au, az, zero_smul, map_zero]))
    let L := K ∙ u
    let π := L.mkQ
    have stable : L ≤ L.comap A := by
      intro v hv
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
      change A (c • u) ∈ L
      rw [map_smul, Au, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
    let D := L.mapQ L A stable
    have transport (v : V) : D (π v) = π (A v) := rfl
    have dinj : Function.Injective D := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro w hw
      obtain ⟨v,rfl⟩ := L.mkQ_surjective w
      have av : A v ∈ L := (Submodule.Quotient.mk_eq_zero L).mp ((transport v).symm.trans hw)
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp av
      have same : v = (c/a) • u := by
        apply inj
        rw [map_smul, Au, smul_smul, div_mul_cancel₀ _ an]
        exact hc.symm
      apply (Submodule.Quotient.mk_eq_zero L).mpr
      exact Submodule.mem_span_singleton.mpr ⟨_,same.symm⟩
    have qdim : Module.finrank K (V ⧸ L) = n := by
      have h := L.finrank_quotient_add_finrank
      rw [finrank_span_singleton un, dimension] at h
      omega
    obtain ⟨e,C,iE,_,step,tri,diag⟩ := ih D dinj qdim
    choose lift projection using fun i => L.mkQ_surjective (e i)
    have proj (i : Fin n) : π (lift i) = e i := projection i
    have diff (i : Fin n) : A (lift i) - ∑ j, C i j • lift j ∈ L := by
      apply (Submodule.Quotient.mk_eq_zero L).mp
      change π (A (lift i) - ∑ j, C i j • lift j) = 0
      rw [map_sub, ← transport, proj, step, map_sum]
      simp only [map_smul, proj, sub_self]
    choose c hc using fun i => Submodule.mem_span_singleton.mp (diff i)
    let e' : Fin (n+1) → V := Fin.lastCases u lift
    let B : Matrix (Fin (n+1)) (Fin (n+1)) K :=
      Fin.lastCases (Fin.lastCases a (fun _ => 0)) (fun i => Fin.lastCases (c i) (C i))
    have independent : LinearIndependent K e' := by
      apply Fintype.linearIndependent_iff.mpr
      intro w zero i
      rw [Fin.sum_univ_castSucc] at zero
      simp only [e', Fin.lastCases_castSucc, Fin.lastCases_last] at zero
      have p := congrArg π zero
      simp only [map_add, map_sum, map_smul, proj, map_zero] at p
      have inL : π u = 0 := Submodule.Quotient.mk_eq_zero L |>.mpr (Submodule.mem_span_singleton_self u)
      rw [inL, smul_zero, add_zero] at p
      have early := Fintype.linearIndependent_iff.mp iE _ p
      have late : w (Fin.last n) = 0 := by
        simp only [early, zero_smul, Finset.sum_const_zero, zero_add] at zero
        exact (smul_eq_zero.mp zero).resolve_right un
      exact Fin.lastCases late early i
    refine ⟨e', B, independent, ?_, ?_, ?_, ?_⟩
    · apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card independent, Fintype.card_fin, dimension]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.sum_univ_castSucc]
        simp [e', B, Au]
      · rw [Fin.sum_univ_castSucc]
        simpa [e', B, add_comm] using (sub_eq_iff_eq_add.mp (hc j).symm)
    · intro i j
      refine Fin.lastCases (fun lt => ?_) (fun i lt => ?_) i
      · refine Fin.lastCases (fun contra => (lt_irrefl _ contra).elim) (fun _ _ => ?_) j lt
        simp [B]
      · refine Fin.lastCases (fun contra => (not_lt_of_ge (Fin.le_last _) contra).elim) (fun k less => ?_) j lt
        simpa [B] using tri i k (Fin.castSucc_lt_castSucc_iff.mp less)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [B] using an
      · simpa [B] using diag j

end ArticleI.Manuscript
