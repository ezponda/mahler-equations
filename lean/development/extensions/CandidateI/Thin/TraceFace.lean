import CandidateI.Thin.ConsSteps

/-!
# Remark 9.4 (`thinscope`), points (1) and (3): the supports of Theorem 2.8 and of the common prime

Article I, `thin.tex`, Remark `thinscope`.

* (1) `trace_face`: under the support hypothesis of Theorem 2.8 (`face`) with primes `p, q` and bases
  `b_i`, the trace at `p` lies in `{e_q} ∪ {x(b_i) : p ∤ b_i}` (`e_q = x(q)`), so it is finite
  (`trace_face_finite`) and Theorem `thin` applies at the prime `p`. This is the sentence of the
  introduction on the supports of Theorem `face`; the one on Corollary `twodirections` is
  `CandidateI.Thin.Scope2.exists_finite_trace_of_dim`.
* (3) `trace_common`: if `ν_p(s) log p ≥ c log s − C` for every supported `s`, then `Λ ⊆ {x_p ≥ c}` and
  the trace at `p` is empty.

The hypothesis on the support is written as in `CandidateI.Principal.theorem_2_8`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto Finset Filter CandidateI.Thin.Final
open scoped Classical Topology

namespace CandidateI.Thin.Scope
noncomputable section

variable {S : Alphabet}

theorem limSupport_mono {T T' : Set ℕ} (h : T ⊆ T') : Fam.limSupport S T ⊆ Fam.limSupport S T' :=
  fun _ hy => MapClusterPt.mono hy (inf_le_inf_left _ (principal_mono.mpr h))

theorem limSupport_union (T T' : Set ℕ) :
    Fam.limSupport S (T ∪ T') ⊆ Fam.limSupport S T ∪ Fam.limSupport S T' := by
  intro y hy
  have e : (atTop ⊓ 𝓟 (T ∪ T') : Filter ℕ) = (atTop ⊓ 𝓟 T) ⊔ (atTop ⊓ 𝓟 T') := by
    rw [← sup_principal, inf_sup_left]
  have h : MapClusterPt y ((atTop ⊓ 𝓟 T) ⊔ (atTop ⊓ 𝓟 T')) (Fam.xvec S) := by
    rw [← e]
    exact hy
  unfold MapClusterPt ClusterPt at h
  rw [Filter.map_sup, inf_sup_left, sup_neBot] at h
  exact h

/-- Limits of the dilations with a share of `p` bounded below. -/
theorem limSupport_share {p : ℕ} (hp : p ∈ S) {c Γ : ℝ} {T : Set ℕ}
    (hT : ∀ s ∈ T, c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p)
    {y : S → ℝ} (hy : y ∈ Fam.limSupport S T) : c ≤ y ⟨p, hp⟩ := by
  refine le_of_forall_pos_sub_le fun ε hε => ?_
  have closed : IsClosed {y : S → ℝ | c - ε ≤ y ⟨p, hp⟩} :=
    isClosed_le continuous_const (continuous_apply _)
  have hlog : Tendsto (fun s : ℕ => Real.log (s : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hmem : Fam.xvec S ⁻¹' {y : S → ℝ | c - ε ≤ y ⟨p, hp⟩} ∈ atTop ⊓ 𝓟 T := by
    refine Filter.eventually_inf_principal.mpr ?_
    filter_upwards [hlog.eventually_gt_atTop (|Γ| / ε), hlog.eventually_gt_atTop 0] with s h1 h0 hs
    have h2 := hT s hs
    have h3 : Γ ≤ ε * Real.log s := by
      rw [div_lt_iff₀ hε] at h1
      nlinarith [le_abs_self Γ]
    change c - ε ≤ (s.factorization p : ℝ) * Real.log p / Real.log s
    rw [le_div_iff₀ h0]
    nlinarith
  have h := ClusterPt.mem_closure_of_mem hy _ (Filter.mem_map.mpr hmem)
  rwa [closed.closure_eq] at h

/-- **Remark 9.4 (3)**: a share of `p` bounded below on the support gives `Λ ⊆ {x_p ≥ c}`, and an
empty trace at `p`. -/
theorem trace_common {L : Labels} {I : Type} (A : I → L → RowRing S) {p : ℕ} (hp : p ∈ S)
    {c Γ : ℝ} (hc : 0 < c)
    (support : ∀ s ∈ listSupport A, c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p) :
    (∀ y ∈ limitingSupport A, c ≤ y ⟨p, hp⟩) ∧ trace A p = ∅ := by
  have h : ∀ y ∈ limitingSupport A, c ≤ y ⟨p, hp⟩ := fun y hy => by
    rw [limitingSupport_eq] at hy
    exact limSupport_share hp support hy
  refine ⟨h, Set.eq_empty_of_forall_notMem ?_⟩
  rintro y ⟨hy, h0⟩
  have := h y hy
  rw [h0 hp] at this
  exact absurd this (not_le.mpr hc)

theorem support_ne_zero (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S) {s : ℕ}
    (h : s ∈ listSupport A) : s ≠ 0 := by
  obtain ⟨i, j, a, -, rfl⟩ := h
  exact Finset.prod_ne_zero_iff.mpr fun ℓ _ => pow_ne_zero _ (hs ℓ ℓ.2).ne_zero

/-- **Remark 9.4 (1)**: under the support hypothesis of Theorem 2.8, the trace at `p` lies in
`{e_q} ∪ {x(b_i) : p ∤ b_i}`. -/
theorem trace_face (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) {c Γ : ℝ} (hc : 0 < c)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 1 < b i)
    (support : ∀ s ∈ listSupport A,
      (s : ℝ) / ((p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p ∨
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j) :
    trace A p ⊆ {Fam.xvec S q} ∪ {y | ∃ i, ¬ p ∣ b i ∧ y = Fam.xvec S (b i)} := by
  have pp : p.Prime := hs p hp
  have pq : q.Prime := hs q hq
  let F : Finset ℕ := Finset.Icc 1 ⌊Γ⌋₊
  have hF : ∀ f ∈ F, f ≠ 0 := fun f hf => by
    have := (Finset.mem_Icc.mp hf).1
    omega
  have inF : ∀ u : ℕ, 1 ≤ u → (u : ℝ) ≤ Γ → u ∈ F := fun u h1 h2 =>
    Finset.mem_Icc.mpr ⟨h1, Nat.le_floor h2⟩
  -- the three classes of dilations
  let T₁ : Set ℕ := {s | ∃ f ∈ F, ∃ k : Fin 2 → ℕ, s = (∏ i, (![p, q] : Fin 2 → ℕ) i ^ k i) * f}
  let T₂ : Set ℕ := {s | c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p}
  let T₃ : ι → Set ℕ := fun i =>
    {s | ∃ f ∈ F, ∃ k : Fin 1 → ℕ, s = (∏ j, (![b i] : Fin 1 → ℕ) j ^ k j) * f}
  have cover : listSupport A ⊆ T₁ ∪ (T₂ ∪ ⋃ i, T₃ i) := by
    intro s hs'
    have s0 : s ≠ 0 := support_ne_zero hs A hs'
    rcases support s hs' with h | h | ⟨i, u, j, h1, h2, rfl⟩
    · left
      have cop : Nat.Coprime (p ^ s.factorization p) (q ^ s.factorization q) :=
        Nat.Coprime.pow _ _ ((Nat.coprime_primes pp pq).mpr ne)
      obtain ⟨w, hw⟩ := cop.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd s p) (Nat.ordProj_dvd s q)
      have pos : (0 : ℝ) < (p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q :=
        mul_pos (pow_pos (by exact_mod_cast pp.pos) _) (pow_pos (by exact_mod_cast pq.pos) _)
      have e : (s : ℝ) = (p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q * w := by
        exact_mod_cast hw
      have w0 : w ≠ 0 := by
        rintro rfl
        exact s0 (by simpa using hw)
      refine ⟨w, inF w (Nat.one_le_iff_ne_zero.mpr w0) ?_,
        ![s.factorization p, s.factorization q], ?_⟩
      · rw [e, mul_div_cancel_left₀ _ pos.ne'] at h
        exact h
      · rw [Fin.prod_univ_two]
        simpa using hw
    · right; left
      exact h
    · right; right
      refine Set.mem_iUnion.mpr ⟨i, u, inF u h1 h2, ![j], ?_⟩
      simp [mul_comm]
  -- limits of products of fixed bases, times a bounded factor
  have hull : ∀ {m : ℕ} (d : Fin m → ℕ), (∀ i, 2 ≤ d i) → ∀ y ∈ Fam.limSupport S
      {s | ∃ f ∈ F, ∃ k : Fin m → ℕ, s = (∏ i, d i ^ k i) * f},
      y ∈ convexHull ℝ (Set.range fun i => Fam.xvec S (d i)) := by
    intro m d hd y hy
    refine CandidateI.Thin.Cons.limSupport_sub_hull (S := S) d hd
      (T := Set.range fun k : Fin m → ℕ => ∏ i, d i ^ k i)
      (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩) (Fam.limSupport_sub_mul S hs hF ?_ hy)
    rintro t ⟨f, hf, k, rfl⟩
    exact ⟨_, ⟨k, rfl⟩, f, hf, rfl⟩
  rintro y ⟨hy, h0⟩
  rw [limitingSupport_eq] at hy
  have y0 := h0 hp
  have fin : ∀ J : Finset ι, y ∈ Fam.limSupport S (⋃ i ∈ J, T₃ i) →
      ∃ i ∈ J, y ∈ Fam.limSupport S (T₃ i) := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro h
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Fam.limSupport,
        MapClusterPt, ClusterPt, principal_empty, inf_bot_eq, Filter.map_bot, Set.mem_ofPred_eq] at h
      exact absurd h (Filter.not_neBot.mpr rfl)
    | insert i J _ ih =>
      intro h
      rw [Finset.set_biUnion_insert] at h
      rcases limSupport_union _ _ h with h | h
      · exact ⟨i, Finset.mem_insert_self _ _, h⟩
      · obtain ⟨i', hi', h⟩ := ih h
        exact ⟨i', Finset.mem_insert_of_mem hi', h⟩
  rcases limSupport_union _ _ (limSupport_mono cover hy) with h | h
  · left
    have two : ∀ i, 2 ≤ (![p, q] : Fin 2 → ℕ) i := by
      intro i
      fin_cases i
      · simpa using pp.two_le
      · simpa using pq.two_le
    refine (CandidateI.Thin.Cons.hull_trace (![p, q] : Fin 2 → ℕ) two hp pp q (fun i hi => ?_)
      (hull _ two y h) y0).1
    fin_cases i
    · simp at hi
    · exact ⟨1, by simp⟩
  rcases limSupport_union _ _ h with h | h
  · have := limSupport_share hp (T := T₂) (fun _ h => h) h
    rw [y0] at this
    exact absurd this (not_le.mpr hc)
  · right
    obtain ⟨i, -, h⟩ := fin univ (by simpa using h)
    have one : ∀ j, 2 ≤ (![b i] : Fin 1 → ℕ) j := by
      intro j
      fin_cases j
      exact hb i
    obtain ⟨e, j, hj⟩ := CandidateI.Thin.Cons.hull_trace (![b i] : Fin 1 → ℕ) one hp pp (b i)
      (fun j _ => ⟨1, by fin_cases j; simp⟩) (hull _ one y h) y0
    refine ⟨i, ?_, e⟩
    fin_cases j
    simpa using hj

/-- **Remark 9.4 (1), conclusion**: the supports of Theorem 2.8 have a finite trace at `p`. -/
theorem trace_face_finite (hs : PrimeSet S) {L : Labels} {I : Type} (A : I → L → RowRing S)
    {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) (ne : p ≠ q) {c Γ : ℝ} (hc : 0 < c)
    {ι : Type} [Fintype ι] (b : ι → ℕ) (hb : ∀ i, 1 < b i)
    (support : ∀ s ∈ listSupport A,
      (s : ℝ) / ((p : ℝ) ^ s.factorization p * (q : ℝ) ^ s.factorization q) ≤ Γ ∨
      c * Real.log s - Γ ≤ (s.factorization p : ℝ) * Real.log p ∨
      ∃ (i : ι) (u j : ℕ), 1 ≤ u ∧ (u : ℝ) ≤ Γ ∧ s = u * b i ^ j) :
    (trace A p).Finite := by
  refine Set.Finite.subset ((Set.finite_singleton _).union
    ((Set.finite_range fun i => Fam.xvec S (b i)).subset ?_))
    (trace_face hs A hp hq ne hc b hb support)
  rintro _ ⟨i, -, rfl⟩
  exact ⟨i, rfl⟩

end
end CandidateI.Thin.Scope
