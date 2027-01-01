import AppendixA.Order.Order

/-!
# Run 158 · Lemma A.4 (`mult:cut`) from Kollár's Lemma A.3

`A152.CutStatement` is proved assuming only `A152.KollarStatement`.

* Non-ambient case (mult.tex 212–225): Kollár's prime product, the weighted pigeonhole
  `cut_from_prime_product`, then a minimal prime below the chosen `P_j`; its dimension and
  degree come from the single-component Bézout `section_dim_deg` (mult.tex 84–95).
* Ambient case `X = ⊥` (mult.tex 209–211): factorization of `Q` into primes; one factor `F`
  has `T · ν(F) ≥ w`; a minimal prime of `(Q)` inside `(F)`.
-/

noncomputable section

namespace A158

open MvPolynomial A152 PowerSeries UniqueFactorizationMonoid

universe u v

variable {C : Type u} [Field C] {σ : Type v}

lemma totalDegree_multiset_prod (s : Multiset (MvPolynomial σ C)) (hs : ∀ f ∈ s, f ≠ 0) :
    s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ f ∈ s, f ≠ 0 := fun f hf => hs f (Multiset.mem_cons_of_mem hf)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hs' 0 h rfl)
    rw [Multiset.prod_cons, totalDegree_mul_of_isDomain ha hp, ih hs', Multiset.map_cons,
      Multiset.sum_cons]

lemma one_le_totalDegree_of_not_isUnit {f : MvPolynomial σ C} (hf : f ≠ 0) (hu : ¬IsUnit f) :
    1 ≤ f.totalDegree := by
  by_contra h
  have h0 : f.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  apply hu
  rw [h0]
  refine (isUnit_iff_ne_zero.mpr fun hc => hf ?_).map (MvPolynomial.C : C →+* MvPolynomial σ C)
  rw [h0, hc, map_zero]

/-- Ambient case (mult.tex 209–211): some prime factor `F` of `Q` has `w ≤ T · ν(F)`. -/
lemma exists_factor (arc : σ → PowerSeries C) {Q : MvPolynomial σ C} (hQ : Q ≠ 0) {T w : ℕ}
    (hT : Q.totalDegree ≤ T) (hw : 0 < w) (hν : (w : ℕ∞) ≤ nu arc Q) :
    ∃ F, Prime F ∧ F ∣ Q ∧ (w : ℕ∞) ≤ (T : ℕ∞) * nu arc F := by
  classical
  set s := factors Q
  obtain ⟨v, hv⟩ := factors_prod hQ
  have hnz : ∀ f ∈ s, f ≠ 0 := fun f hf => (prime_of_factor f hf).ne_zero
  have hνQ : nu arc Q = (s.map (nu arc)).sum := by
    rw [← hv, nu_mul, nu_unit arc v.isUnit, add_zero, nu_multiset_prod]
  have hdeg : Multiset.card s ≤ Q.totalDegree := by
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hnz 0 h rfl)
    have e : Q.totalDegree = s.prod.totalDegree + (v : MvPolynomial σ C).totalDegree := by
      rw [← hv, totalDegree_mul_of_isDomain hp v.ne_zero]
    rw [e, totalDegree_multiset_prod s hnz]
    refine le_trans ?_ (Nat.le_add_right _ _)
    calc Multiset.card s = (s.map (fun _ => (1 : ℕ))).sum := by simp
      _ ≤ (s.map totalDegree).sum := Multiset.sum_map_le_sum_map _ _ fun f hf =>
          one_le_totalDegree_of_not_isUnit (hnz f hf) (prime_of_factor f hf).not_isUnit
  by_cases hs : s = 0
  · rw [hνQ, hs] at hν; simp at hν; omega
  obtain ⟨F, hF, hmax⟩ := Multiset.exists_max_image (nu arc) hs
  refine ⟨F, prime_of_factor F hF, ?_, ?_⟩
  · exact (Multiset.dvd_prod hF).trans (Dvd.intro _ hv)
  calc (w : ℕ∞) ≤ (s.map (nu arc)).sum := hνQ ▸ hν
    _ ≤ (s.map (fun _ => nu arc F)).sum := Multiset.sum_map_le_sum_map _ _ hmax
    _ = (Multiset.card s : ℕ∞) * nu arc F := by simp [nsmul_eq_mul]
    _ ≤ (T : ℕ∞) * nu arc F := by gcongr; exact_mod_cast hdeg.trans hT

section Finite

variable [Fintype σ]

lemma card_pos_of_dim {X' : Ideal (MvPolynomial σ C)} (h : dim X' + 1 = dim (⊥ : Ideal (MvPolynomial σ C))) :
    1 ≤ Fintype.card σ := by
  rw [dim_bot, Nat.card_eq_fintype_card] at h
  by_contra hc
  have h0 : Fintype.card σ = 0 := by omega
  rw [h0] at h
  have hd : dim X' ≠ ⊥ := fun hb => by simp [hb] at h
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp hd
  rw [← hd] at h
  have : d + 1 = 0 := by exact_mod_cast h
  simp at this

/-- **Lemma A.4 (`mult:cut`)**, conditional only on Kollár's Lemma A.3. Any field. -/
theorem cut (hK : KollarStatement C σ) (arc : σ → PowerSeries C) (X : Ideal (MvPolynomial σ C))
    (Q : MvPolynomial σ C) (H T w : ℕ) (hX : X.IsPrime) (hH : deg X = H) (hQ : Q ∉ X)
    (hT : Q.totalDegree ≤ T) (hw : 0 < w) (hμ : (w : ℕ∞) ≤ mu arc X)
    (hν : (w : ℕ∞) ≤ nu arc Q) :
    ∃ X' ∈ (X ⊔ Ideal.span {Q}).minimalPrimes,
      dim X' + 1 = dim X ∧ deg X' ≤ H * T ∧
      (w : ℕ∞) ≤ ((Fintype.card σ * H * T : ℕ) : ℕ∞) * mu arc X' ∧
      (X = ⊥ → (w : ℕ∞) ≤ (T : ℕ∞) * mu arc X') := by
  by_cases hX0 : X = ⊥
  · subst hX0
    have hH1 : H = 1 := by exact_mod_cast hH.symm.trans deg_bot
    subst hH1
    have hQ0 : Q ≠ 0 := fun h => hQ (h ▸ Submodule.zero_mem _)
    obtain ⟨F, hFp, hFQ, hFw⟩ := exists_factor arc hQ0 hT hw hν
    have hFprime : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hFp.ne_zero).2 hFp
    have hle : (⊥ : Ideal (MvPolynomial σ C)) ⊔ Ideal.span {Q} ≤ Ideal.span {F} := by
      rw [bot_sup_eq, Ideal.span_singleton_le_span_singleton]; exact hFQ
    obtain ⟨X', hX', hX'F⟩ := Ideal.exists_minimalPrimes_le hle
    obtain ⟨hdim, hdeg⟩ := section_dim_deg hX hQ hT hX'
    have hμ' : (w : ℕ∞) ≤ (T : ℕ∞) * mu arc X' :=
      hFw.trans (by gcongr; rw [← mu_span_singleton arc F]; exact mu_anti arc hX'F)
    refine ⟨X', hX', hdim, by simpa [deg_bot] using hdeg, ?_, fun _ => hμ'⟩
    have hc := card_pos_of_dim hdim
    have hTT : T ≤ Fintype.card σ * 1 * T := by nlinarith
    exact hμ'.trans (by gcongr)
  · obtain ⟨k, P, a, hP, hprod, hsum⟩ := hK X Q H T hX hX0 hH hT hQ
    obtain ⟨j, hj⟩ := cut_from_prime_product arc P a _ hprod _ hsum w (by exact_mod_cast hw)
      (le_nu_of_mem_sup arc hμ hν)
    have := (hP j).1
    obtain ⟨X', hX', hX'P⟩ := Ideal.exists_minimalPrimes_le (hP j).2.1
    obtain ⟨hdim, hdeg⟩ := section_dim_deg hX hQ hT hX'
    refine ⟨X', hX', hdim, by rw [mul_comm, ← hH]; exact hdeg, ?_, fun h => absurd h hX0⟩
    exact hj.trans (by gcongr; exact mu_anti arc hX'P)

theorem cutStatement [IsAlgClosed C] (hK : KollarStatement C σ) : CutStatement C σ :=
  fun arc X Q H T w hX hH hQ hT hw hμ hν => cut hK arc X Q H T w hX hH hQ hT hw hμ hν

end Finite

end A158
