import Core.Twist134
namespace II135
open Polynomial
variable {R : Type} [CommRing R] [IsDomain R]
theorem pseudo (J : Ideal R[X]) (M : R[X]) (m : M ∈ J) (nz : M ≠ 0)
    (least : ∀ F ∈ J, F ≠ 0 → M.natDegree ≤ F.natDegree)
    (F : R[X]) (f : F ∈ J) : ∃ c : R, c ≠ 0 ∧ M ∣ C c * F := by
  induction F using WellFounded.induction (measure (fun Q : R[X] => Q.natDegree)).wf with
  | h F ih =>
    by_cases z : F = 0
    · exact ⟨1,one_ne_zero,by simp [z]⟩
    have le := least F f z
    let A := C M.leadingCoeff * F
    let B := C F.leadingCoeff * X^(F.natDegree-M.natDegree) * M
    have ma := leadingCoeff_ne_zero.mpr nz
    have fa := leadingCoeff_ne_zero.mpr z
    have an : A ≠ 0 := mul_ne_zero (C_ne_zero.mpr ma) z
    have bn : B ≠ 0 := mul_ne_zero (mul_ne_zero (C_ne_zero.mpr fa) (pow_ne_zero _ X_ne_zero)) nz
    have ad : A.natDegree = F.natDegree := by simp [A,natDegree_mul,ma,z]
    have bd : B.natDegree = F.natDegree := by
      unfold B
      rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr fa) (pow_ne_zero _ X_ne_zero)) nz,
        natDegree_mul (C_ne_zero.mpr fa) (pow_ne_zero _ X_ne_zero),natDegree_C,zero_add,natDegree_X_pow,
        Nat.sub_add_cancel le]
    have lt : (A-B).degree < A.degree := by
      apply degree_sub_lt_left _ an
      · simp only [A,B,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]; exact mul_comm _ _
      rw [degree_eq_natDegree an,degree_eq_natDegree bn,ad,bd]
    have go : ∃ c : R, c ≠ 0 ∧ M ∣ C c * (A-B) := by
      by_cases e : A-B = 0
      · exact ⟨1,one_ne_zero,by simp [e]⟩
      exact ih (A-B) (show (A-B).natDegree < F.natDegree from ad ▸ natDegree_lt_natDegree e lt)
        (J.sub_mem (J.mul_mem_left _ f) (J.mul_mem_left _ m))
    obtain ⟨c,hc,d⟩ := go
    rw [mul_sub] at d
    refine ⟨c * M.leadingCoeff,mul_ne_zero hc ma,?_⟩
    rw [map_mul,mul_assoc]
    exact (dvd_sub_left (dvd_mul_of_dvd_right (dvd_mul_left M _) (C c))).mp d
theorem unique (J : Ideal R[X]) (dense : ∀ c : R, C c ∈ J → c = 0)
    (P : R[X]) (prime : Prime P) (hP : P ∈ J) (Q : R[X]) (hQ : Q ∈ J) : P ∣ Q := by
  classical
  have ex : ∃ n : ℕ, ∃ M ∈ J, M ≠ (0 : R[X]) ∧ M.natDegree = n :=
    ⟨_,P,hP,prime.ne_zero,rfl⟩
  obtain ⟨M,m,nz,deg⟩ := Nat.find_spec ex
  have least (F) (f : F ∈ J) (z : F ≠ 0) : M.natDegree ≤ F.natDegree := by
    rw [deg]
    exact Nat.find_min' ex ⟨F,f,z,rfl⟩
  have pos (F) (f : F ∈ J) (z : F ≠ 0) : 0 < F.natDegree := by
    by_contra! h
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [e] at f
    exact z (e.trans (by rw [dense _ f,map_zero]))
  obtain ⟨c,hc,A,e⟩ := pseudo J M m nz least P hP
  have N : M*A ≠ 0 := e ▸ mul_ne_zero (C_ne_zero.mpr hc) prime.ne_zero
  have pm : P ∣ M := by
    rcases prime.dvd_or_dvd (show P ∣ M*A by rw [← e]; exact dvd_mul_left _ _) with t|t
    · exact t
    have an := right_ne_zero_of_mul N
    have l := natDegree_le_of_dvd t an
    have de := congrArg natDegree e
    rw [natDegree_mul (C_ne_zero.mpr hc) prime.ne_zero,natDegree_C,natDegree_mul nz an] at de
    have := pos M m nz
    omega
  obtain ⟨b,hb,d⟩ := pseudo J M m nz least Q hQ
  apply (prime.dvd_or_dvd (pm.trans d)).resolve_left
  intro t
  exact hb (dense _ (J.mem_of_dvd t hP))
theorem denseSubset {Y K : Type} [Field K] (ev : Y → R[X] →+* K)
    (dense : ∀ c : R, (∀ y, ev y (C c) = 0) → c = 0)
    (P : R[X]) (prime : Prime P) (hP : ∀ y, ev y P = 0)
    (Q : R[X]) (hQ : ∀ y, ev y Q = 0) : P ∣ Q := by
  let J := ⨅ y, RingHom.ker (ev y)
  have mem (F : R[X]) : F ∈ J ↔ ∀ y, ev y F = 0 := by
    simp [J,RingHom.mem_ker]
  exact unique J (fun c e => dense c ((mem _).mp e)) P prime ((mem _).mpr hP) Q ((mem _).mpr hQ)
