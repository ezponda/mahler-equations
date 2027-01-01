import AppendixA.HilbertUpper.Rank

/-!
# Run 173 · Chardin's count for a family of sections

mult.tex 248–267 (II-R10-rc2), upper bound of Lemma A.5: "degree `m` restrictions … are
determined by the sections by all `d`-subsets of `m+d` general hyperplanes … A degree `m`
form vanishing at all these points vanishes on each first section by induction … Distinct
first sections share no component. A proper cut by the form would therefore contain
components of total degree `(m+d) deg X > m deg X`, impossible. Counting evaluations proves
the bound."

`Fam P s d` abstracts the sections `P_D` (`D ⊆ s`, `#D ≤ d`): primes of dimension `d - #D`
and degree `deg P_∅`, increasing in `D`, with distinct one-step enlargements. Over any field:

* `inj`: a polynomial of degree `≤ m` in every `P_D` with `#D = d`, `#s = m + d`, lies in `P_∅`
  (induction on `d` with the elementary Bézout bound `A160.bezoutStatement`);
* `count`: `h_{P_∅}(m) ≤ deg P_∅ · C(m+d, d)`.
-/

noncomputable section

namespace A173

open MvPolynomial A152 A158 A160 A163 Filter

universe u v w

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ] {ι : Type w} [DecidableEq ι]

/-- Sections `P_D` by `D ⊆ s`, `#D ≤ d`. -/
structure Fam (P : Finset ι → Ideal (MvPolynomial σ K)) (s : Finset ι) (d : ℕ) : Prop where
  prime : ∀ D ⊆ s, D.card ≤ d → (P D).IsPrime
  dim : ∀ D ⊆ s, D.card ≤ d → dim (P D) = ((d - D.card : ℕ) : WithBot ℕ∞)
  deg : ∀ D ⊆ s, D.card ≤ d → deg (P D) = deg (P ∅)
  mono : ∀ D ⊆ s, ∀ i ∈ s, i ∉ D → D.card < d → P D ≤ P (insert i D)
  ne : ∀ D ⊆ s, ∀ i ∈ s, ∀ j ∈ s, i ∉ D → j ∉ D → i ≠ j → D.card < d →
    P (insert i D) ≠ P (insert j D)

omit [Fintype σ] in
lemma Fam.restrict {P : Finset ι → Ideal (MvPolynomial σ K)} {s : Finset ι} {d : ℕ}
    (h : Fam P s (d + 1)) {i : ι} (hi : i ∈ s) :
    Fam (fun D => P (insert i D)) (s.erase i) d := by
  have hsub : ∀ D ⊆ s.erase i, insert i D ⊆ s := fun D hD =>
    Finset.insert_subset hi (hD.trans (Finset.erase_subset _ _))
  have hnot : ∀ D ⊆ s.erase i, i ∉ D := fun D hD hiD =>
    (Finset.mem_erase.mp (hD hiD)).1 rfl
  have hcard : ∀ D ⊆ s.erase i, (insert i D).card = D.card + 1 := fun D hD =>
    Finset.card_insert_of_notMem (hnot D hD)
  refine ⟨fun D hD hc => h.prime _ (hsub D hD) (by rw [hcard D hD]; omega),
    fun D hD hc => ?_, fun D hD hc => ?_, fun D hD j hj hjD hc => ?_,
    fun D hD j hj j' hj' hjD hj'D hjj' hc => ?_⟩
  · rw [h.dim _ (hsub D hD) (by rw [hcard D hD]; omega), hcard D hD,
      show d + 1 - (D.card + 1) = d - D.card by omega]
  · rw [h.deg _ (hsub D hD) (by rw [hcard D hD]; omega),
      h.deg _ (hsub ∅ (Finset.empty_subset _)) (by simp)]
  · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    show P (insert i D) ≤ P (insert i (insert j D))
    rw [Finset.insert_comm i j D]
    exact h.mono _ (hsub D hD) j (Finset.mem_of_mem_erase hj)
      (by simp [hji, hjD]) (by rw [hcard D hD]; omega)
  · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hj'i : j' ≠ i := (Finset.mem_erase.mp hj').1
    show P (insert i (insert j D)) ≠ P (insert i (insert j' D))
    rw [Finset.insert_comm i j D, Finset.insert_comm i j' D]
    exact h.ne _ (hsub D hD) j (Finset.mem_of_mem_erase hj) j' (Finset.mem_of_mem_erase hj')
      (by simp [hji, hjD]) (by simp [hj'i, hj'D]) hjj' (by rw [hcard D hD]; omega)

/-- mult.tex 256–262: a form of degree `≤ m` vanishing on all `d`-fold sections by `m + d`
hyperplanes vanishes on the variety. -/
theorem inj {m : ℕ} {F : MvPolynomial σ K} (hF : F.totalDegree ≤ m) :
    ∀ (d : ℕ) (P : Finset ι → Ideal (MvPolynomial σ K)) (s : Finset ι), Fam P s d →
      s.card = m + d → (∀ D ⊆ s, D.card = d → F ∈ P D) → F ∈ P ∅ := by
  intro d
  induction d with
  | zero =>
    intro P s _ _ hD
    exact hD ∅ (Finset.empty_subset _) rfl
  | succ d ih =>
    intro P s hP hs hD
    have hone : ∀ i ∈ s, F ∈ P {i} := by
      intro i hi
      have h := ih (fun D => P (insert i D)) (s.erase i) (hP.restrict hi)
        (by rw [Finset.card_erase_of_mem hi]; omega) (fun D hDs hDc => by
          have hiD : i ∉ D := fun hiD => (Finset.mem_erase.mp (hDs hiD)).1 rfl
          exact hD (insert i D) (Finset.insert_subset hi (hDs.trans (Finset.erase_subset _ _)))
            (by rw [Finset.card_insert_of_notMem hiD, hDc]))
      simpa using h
    by_contra hF0
    have hP0 : (P ∅).IsPrime := hP.prime ∅ (Finset.empty_subset _) (by simp)
    have hsing : ∀ i ∈ s, {i} ⊆ s := fun i hi => Finset.singleton_subset_iff.mpr hi
    have hle : ∀ i ∈ s, P ∅ ⊔ Ideal.span {F} ≤ P {i} := fun i hi => by
      refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (hone i hi))
      have := hP.mono ∅ (Finset.empty_subset _) i hi (Finset.notMem_empty i) (by simp)
      simpa using this
    have hprime1 : ∀ i ∈ s, (P {i}).IsPrime := fun i hi =>
      hP.prime _ (hsing i hi) (by simp)
    obtain ⟨i0, hi0⟩ : s.Nonempty := by rw [← Finset.card_pos]; omega
    have hne : P ∅ ⊔ Ideal.span {F} ≠ ⊤ := fun htop =>
      (hprime1 i0 hi0).ne_top (top_le_iff.mp (htop ▸ hle i0 hi0))
    have hdim0 : dim (P ∅) = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [hP.dim ∅ (Finset.empty_subset _) (by simp)]; simp
    obtain ⟨hdim, hsum⟩ := bezoutStatement (C := K) (σ := σ) (P ∅) F m (d + 1) hP0 hdim0 hF0 hF hne
    have hmin : ∀ i ∈ s, P {i} ∈ (P ∅ ⊔ Ideal.span {F}).minimalPrimes := by
      intro i hi
      have := hprime1 i hi
      obtain ⟨X', hX', hX'le⟩ := Ideal.exists_minimalPrimes_le (hle i hi)
      have hX'p : X'.IsPrime := hX'.1.1
      obtain ⟨k, hk⟩ := dim_nat hX'p
      have h1 := hdim X' hX'
      rw [hk] at h1
      have hkd : k = d := by
        have : k + 1 = d + 1 := by exact_mod_cast h1
        omega
      have hdi : dim (P {i}) = (d : WithBot ℕ∞) := by
        rw [hP.dim _ (hsing i hi) (by simp)]; simp
      have heq := eq_of_le_of_dim_eq hX'p (hprime1 i hi) hX'le (by rw [hk, hdi, hkd])
      rwa [← heq]
    have hinj : Set.InjOn (fun i => P {i}) s := fun i hi j hj hij => by
      by_contra h
      exact hP.ne ∅ (Finset.empty_subset _) i hi j hj (Finset.notMem_empty i)
        (Finset.notMem_empty j) h (by simp) (by simpa using hij)
    have hS := hsum (s.image fun i => P {i}) (by
      intro X hX
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hX)
      exact hmin i hi)
    rw [Finset.sum_image hinj] at hS
    have hdeg : ∀ i ∈ s, deg (P {i}) = deg (P ∅) := fun i hi =>
      hP.deg _ (hsing i hi) (by simp)
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, hs, nsmul_eq_mul] at hS
    have hpos := deg_pos hP0.ne_top
    push_cast at hS
    nlinarith

/-- `h_I(m) ≤ h_J(m)` when every polynomial of degree `≤ m` in `J` lies in `I`. -/
lemma hilb_le_of_restrict {I J : Ideal (MvPolynomial σ K)} {m : ℕ}
    (h : ∀ F : MvPolynomial σ K, F.totalDegree ≤ m → F ∈ J → F ∈ I) : hilb I m ≤ hilb J m := by
  have hI := hilb_add_finrank I m
  have hJ := hilb_add_finrank J m
  have hle : (J.restrictScalars K).comap (restrictTotalDegree σ K m).subtype ≤
      (I.restrictScalars K).comap (restrictTotalDegree σ K m).subtype :=
    fun F hF => h F ((mem_restrictTotalDegree _ _ _).mp F.2) hF
  have := Submodule.finrank_mono hle
  omega

/-- A prime of dimension `0`: `h(m) ≤ deg`. -/
lemma hilb_le_deg_of_dim_zero {Q : Ideal (MvPolynomial σ K)} (hQ : Q.IsPrime)
    (hd : dim Q = ((0 : ℕ) : WithBot ℕ∞)) (m : ℕ) : (hilb Q m : ℚ) ≤ deg Q := by
  obtain ⟨p, hp⟩ := exists_isHilbPoly Q
  have h0 : p.natDegree = 0 := by
    have := (dim_eq hQ hp).symm.trans hd
    exact_mod_cast this
  obtain ⟨M, hM⟩ := (hp.and (eventually_ge_atTop m)).exists
  have hdeg : deg Q = p.eval (M : ℚ) := by
    rw [deg_eq hp, OAI.NumberTheory.Transcendence.PeriodRelations.Groebner.projectiveDegree,
      h0, Nat.factorial_zero, Nat.cast_one, one_mul, Polynomial.leadingCoeff, h0]
    conv_rhs => rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
    rw [Polynomial.eval_C]
  rw [hdeg, hM.1]
  exact_mod_cast hilb_mono Q hM.2

/-- mult.tex 265–267: counting evaluations, `h_{P_∅}(m) ≤ deg P_∅ · C(m+d, d)`. -/
theorem count {P : Finset ι → Ideal (MvPolynomial σ K)} {s : Finset ι} {d m : ℕ}
    (hP : Fam P s d) (hs : s.card = m + d) :
    (hilb (P ∅) m : ℚ) ≤ deg (P ∅) * ((m + d).choose d) := by
  classical
  set T := s.powersetCard d
  have h1 : hilb (P ∅) m ≤ hilb ((T.image P).inf id) m := by
    refine hilb_le_of_restrict fun F hF hFm => ?_
    refine inj hF d P s hP hs fun D hDs hDc => ?_
    have hDT : D ∈ T := Finset.mem_powersetCard.mpr ⟨hDs, hDc⟩
    exact Finset.inf_le (f := id) (Finset.mem_image_of_mem P hDT) hFm
  have h2 := hilb_finset_inf_le (T.image P) m
  have h3 : ∑ J ∈ T.image P, hilb J m ≤ ∑ D ∈ T, hilb (P D) m :=
    Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _
  have h4 : ∀ D ∈ T, (hilb (P D) m : ℚ) ≤ deg (P ∅) := by
    intro D hD
    obtain ⟨hDs, hDc⟩ := Finset.mem_powersetCard.mp hD
    rw [← hP.deg D hDs hDc.le]
    exact hilb_le_deg_of_dim_zero (hP.prime D hDs hDc.le)
      (by rw [hP.dim D hDs hDc.le, hDc, Nat.sub_self]) m
  calc (hilb (P ∅) m : ℚ) ≤ ∑ D ∈ T, (hilb (P D) m : ℚ) := by
        exact_mod_cast (h1.trans h2).trans h3
    _ ≤ ∑ _D ∈ T, deg (P ∅) := Finset.sum_le_sum h4
    _ = deg (P ∅) * ((m + d).choose d) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hs, mul_comm]

end A173
