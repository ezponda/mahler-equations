import Exact.Targets

/-! A finite band test on a proposed fast subspace. The uniform denominator
for each fixed band is an input. A polynomial numerator of any bounded
degree is allowed, and no bound uniform in the band is required. -/
noncomputable section
namespace BandCheck
open ArticleI PowerSeries
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem finite_test (a : ℕ → V →ₗ[K] Series) (W : Submodule K Series) :
    ∃ B : ℕ, ∀ u, (∀ i < B, a i u ∈ W) → ∀ i, a i u ∈ W := by
  let S (n : ℕ) := ⨅ i : Fin n, W.comap (a i.val)
  have iffS (n : ℕ) (u : V) : u ∈ S n ↔ ∀ i < n, a i u ∈ W := by
    simp [S, Submodule.mem_iInf,Fin.forall_iff]
  let f (n : ℕ) := Module.finrank K (S n)
  have ex : ∃ t, ∃ n, f n = t := ⟨_,0,rfl⟩
  obtain ⟨B,e⟩ := Nat.find_spec ex
  refine ⟨B,?_⟩
  intro u h i
  let n := B+i+1
  have le : S n ≤ S B := by
    intro w hw
    exact (iffS B w).mpr (fun j hj => (iffS n w).mp hw j (by unfold n;omega))
  have same := Submodule.eq_of_le_of_finrank_le le
    (show f B ≤ f n by rw [e];exact Nat.find_min' ex ⟨n,rfl⟩)
  have hB := (iffS B u).mpr h
  rw [← same] at hB
  exact (iffS n u).mp hB i (by unfold n;omega)

theorem rational_block {D P : Polynomial K} {U : Series} {n : ℕ}
    (nz : (D : Series) ≠ 0) (eq : (D : Series) * U = (P : Series))
    (np : ∀ Q : Polynomial K, U ≠ (Q : Series)) (start : P.natDegree < n) :
    ∃ j, n ≤ j ∧ j < n + D.natDegree ∧ coeff j U ≠ 0 := by
  by_contra! silent
  let b := n + D.natDegree
  have t : trunc b U = trunc n U := by
    apply Polynomial.ext
    intro j
    rw [coeff_trunc,coeff_trunc]
    by_cases v : j < n
    · rw [if_pos v,if_pos (show j < b by unfold b;omega)]
    rw [if_neg v]
    split
    next hi => exact silent j (by omega) hi
    rfl
  have tn : (trunc n U).natDegree < n := by
    cases n with
    | zero => omega
    | succ i => exact natDegree_trunc_lt U i
  have lt : (D * trunc n U).natDegree < b :=
    Polynomial.natDegree_mul_le.trans_lt (by unfold b;omega)
  have e := congrArg (trunc b) eq
  rw [← trunc_mul_trunc (D:Series) U,t,← Polynomial.coe_mul,trunc_coe_eq_self lt,
    trunc_coe_eq_self (by unfold b;omega : P.natDegree < b)] at e
  apply np (trunc n U)
  apply mul_left_cancel₀ nz
  rw [eq,← Polynomial.coe_mul,e]

theorem uniform_hit (a : ℕ → V →ₗ[K] Series) (W : Submodule K Series)
    (poly : ∀ P : Polynomial K, (P : Series) ∈ W)
    (rat : ∀ i, ∃ (D : Polynomial K) (h : ℕ), (D : Series) ≠ 0 ∧
      ∀ u, ∃ P : Polynomial K, P.natDegree ≤ h ∧ (D : Series) * a i u = (P : Series)) :
    ∃ B L : ℕ, ∀ u, (∃ i, a i u ∉ W) → ∀ n : ℕ, L ≤ n →
      ∃ i < B, ∃ j, n ≤ j ∧ j < n+L ∧ coeff j (a i u) ≠ 0 := by
  obtain ⟨B,hB⟩ := finite_test a W
  choose D h nz rep using rat
  let bound (i : ℕ) := (D i).natDegree + h i + 1
  refine ⟨B,(Finset.range B).sup bound,?_⟩
  intro u hu n hN
  have ex : ∃ i < B, a i u ∉ W := by
    by_contra! bad
    obtain ⟨i,hi⟩ := hu
    exact hi (hB u bad i)
  obtain ⟨i,hi,miss⟩ := ex
  have b := Finset.le_sup (f:=bound) (Finset.mem_range.mpr hi)
  change (D i).natDegree + h i + 1 ≤ (Finset.range B).sup bound at b
  obtain ⟨P,hP,eq⟩ := rep i u
  have np : ∀ Q : Polynomial K, a i u ≠ (Q : Series) := by
    intro Q e
    exact miss (e ▸ poly Q)
  obtain ⟨j,l,r,ne⟩ := rational_block (nz i) eq np (by omega : P.natDegree < n)
  exact ⟨i,hi,j,l,by omega,ne⟩

end BandCheck
