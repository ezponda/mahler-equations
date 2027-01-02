import AppendixA.HilbertUpper.Generic

/-!
# Lemma A.5, upper bound (mult.tex 303–317, proof 333–359)

`h_X(m) ≤ deg X · C(m+d, d)` for a prime `X` of dimension `d` over an infinite field: the generic
sections `P_D` (`A173.Generic`) form a Chardin family (`A173.Fam`), `A173.count` bounds the Hilbert
function of `P_∅`, and `h_X(m) ≤ h_{P_∅}(m)`.
-/

universe u v

namespace A173

open MvPolynomial A152 A158 A160 A163 OAI.NumberTheory.Transcendence.PeriodRelations.Groebner

noncomputable section

section Family

variable {k : Type u} [Field k] {σ : Type v} {I : Ideal (MvPolynomial σ k)} [I.IsPrime]
  {d : ℕ} {τ : Fin d → MvPolynomial σ k ⧸ I} {lam : ℕ → k} {M : ℕ}

local notation "Bq" => MvPolynomial σ k ⧸ I
local notation "ka" => MvPolynomial (Fin M) k
local notation "Kf" => FractionRing (MvPolynomial (Fin M) k)
local notation "Ba" => MvPolynomial (Fin M) (MvPolynomial σ k ⧸ I)
local notation "Om" => FractionRing (MvPolynomial (Fin M) (MvPolynomial σ k ⧸ I))

omit [I.IsPrime] in
lemma C_sub_X_ne (b : Bq) (i : Fin M) (hB : Nontrivial Bq) :
    (C b - MvPolynomial.X i : Ba) ≠ 0 := by
  intro h0
  have h1 : AddMonoidAlgebra.coeff (C b - MvPolynomial.X i : Ba) (Finsupp.single i 1) = -1 := by
    rw [coeff_sub, coeff_C, coeff_X, if_neg (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      zero_sub, if_pos rfl]
  rw [h0] at h1
  have h2 : AddMonoidAlgebra.coeff (0 : Ba) (Finsupp.single i 1) = 0 := by simp
  rw [h2] at h1
  exact one_ne_zero (neg_eq_zero.mp h1.symm)

/-- `P_D ⊆ P_{D ∪ i}` (mult.tex 353: the sections are nested). -/
lemma mono_of {D : Finset (Fin M)} {i : Fin M} (h : HInj I τ lam M D)
    (h' : HInj I τ lam M (insert i D)) :
    RingHom.ker (psi I τ lam M D h) ≤ RingHom.ker (psi I τ lam M (insert i D) h') := by
  intro F hF
  rw [RingHom.mem_ker] at hF ⊢
  obtain ⟨a, ha, hq⟩ := clear (A := ka) (K := Kf) ({()} : Finset Unit) (fun _ => F)
  obtain ⟨F', hF'⟩ := hq () (Finset.mem_singleton_self _)
  have h1 : Phi I τ lam M D F' = 0 := by
    apply IsFractionRing.injective Ba Om
    rw [← psi_map_ka h, hF', map_mul, hF, mul_zero, map_zero]
  have h2 := psi_map_ka h' F'
  rw [Phi_insert, h1, map_zero, map_zero, hF', map_mul, psi_C] at h2
  have hne : kap I τ lam M (insert i D) h' (algebraMap ka Kf a) ≠ 0 :=
    (map_ne_zero _).mpr (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha))
  exact (mul_eq_zero.mp h2).resolve_left hne

/-- Distinct first sections are distinct (mult.tex 354). -/
lemma ne_of {D : Finset (Fin M)} {i j : Fin M} (hij : i ≠ j) (hiD : i ∉ D)
    (hi : HInj I τ lam M (insert i D)) (hj : HInj I τ lam M (insert j D)) :
    RingHom.ker (psi I τ lam M (insert i D) hi) ≠ RingHom.ker (psi I τ lam M (insert j D) hj) := by
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (uu I τ lam M i)
  have hval : ∀ (D' : Finset (Fin M)) (h' : HInj I τ lam M D'),
      psi I τ lam M D' h' (map (algebraMap k Kf) p - C (algebraMap ka Kf (MvPolynomial.X i))) =
      algebraMap Ba Om (C (uu I τ lam M i) - kap0 (k := k) D' (uu I τ lam M) (MvPolynomial.X i)) := by
    intro D' h'
    rw [map_sub, psi_map_k, hp, psi_C, kap_algebraMap, map_sub]
  intro heq
  have h1 : map (algebraMap k Kf) p - C (algebraMap ka Kf (MvPolynomial.X i)) ∈
      RingHom.ker (psi I τ lam M (insert i D) hi) := by
    rw [RingHom.mem_ker, hval]
    simp [kap0]
  rw [heq, RingHom.mem_ker, hval] at h1
  have hiD' : i ∉ insert j D := by simp [hij, hiD]
  simp only [kap0, aeval_X, hiD', if_false] at h1
  exact C_sub_X_ne _ _ inferInstance (IsFractionRing.injective Ba Om (h1.trans (map_zero _).symm))

variable [Fintype σ]

/-- The generic sections form a Chardin family on `m + d` hyperplanes. -/
theorem fam_Fam (hlam : Function.Injective lam) {S : Finset Bq} {Δ : Bq} {c : ℕ}
    (hτs : ∀ l, τ l ∈ Submodule.span k (Set.range (coord I))) (hSind : IndP (F := k) τ S id)
    (hΔ : Δ ≠ 0) (hb : ∀ b ∈ S, b ∈ productsLe k (coord I) c)
    (hU : ∀ m, (productsLe k (coord I) m).map (LinearMap.mulLeft k Δ) ≤
      S.sup fun b => (productsLe k τ (m + c)).map (LinearMap.mulLeft k b))
    (hS : 1 ≤ S.card) :
    Fam (fam I τ lam M) Finset.univ d := by
  have hne : S.Nonempty := Finset.card_pos.mp hS
  have hH : ∀ D : Finset (Fin M), D.card ≤ d → HInj I τ lam M D :=
    fun D hD => hinj hlam D hD hne hSind
  have hR : ∀ (D : Finset (Fin M)) (hD : D.card ≤ d),
      dimN (RingHom.ker (psi I τ lam M D (hH D hD))) = d - D.card ∧
        deg (RingHom.ker (psi I τ lam M D (hH D hD))) = S.card :=
    fun D hD => rank_D (hH D hD) hlam hD hτs hSind hΔ hb hU hS
  have h0 : (∅ : Finset (Fin M)).card ≤ d := by simp
  refine ⟨fun D _ hD => ?_, fun D _ hD => ?_, fun D _ hD => ?_,
    fun D _ i _ hiD hD => ?_, fun D _ i _ j _ hiD _ hij hD => ?_⟩
  · rw [fam_eq (hH D hD)]
    exact RingHom.ker_isPrime _
  · rw [fam_eq (hH D hD), dim_eq_dimN (RingHom.ker_isPrime _), (hR D hD).1]
  · rw [fam_eq (hH D hD), fam_eq (hH ∅ h0), (hR D hD).2, (hR ∅ h0).2]
  · have hD' : (insert i D).card ≤ d := by
      rw [Finset.card_insert_of_notMem hiD]
      omega
    rw [fam_eq (hH D hD.le), fam_eq (hH _ hD')]
    exact mono_of _ _
  · have hDi : (insert i D).card ≤ d := by
      rw [Finset.card_insert_of_notMem hiD]
      omega
    have hDj : (insert j D).card ≤ d := by
      rw [Finset.card_insert_of_notMem ‹j ∉ D›]
      omega
    rw [fam_eq (hH _ hDi), fam_eq (hH _ hDj)]
    exact ne_of hij hiD _ _

/-- `h_X(m) ≤ h_{P_∅}(m)`: extending scalars to `K` does not lower the Hilbert function. -/
lemma hilb_le_fam (h0 : HInj I τ lam M ∅) (m : ℕ) :
    hilb I m ≤ hilb (RingHom.ker (psi I τ lam M ∅ h0)) m := by
  classical
  rw [hilb_eq, hilb_eq]
  let v := Module.finBasis k (productsLe k (coord I) m)
  have hli : LinearIndependent k (fun i => (v i : Bq)) :=
    v.linearIndependent.map' (productsLe k (coord I) m).subtype (Submodule.ker_subtype _)
  haveI : IsEmpty {i // i ∈ (∅ : Finset (Fin M))} := ⟨fun i => Finset.notMem_empty _ i.2⟩
  have hind0 : IndP (F := k) (Sum.elim (Empty.elim : Empty → Bq)
      fun i : {i // i ∈ (∅ : Finset (Fin M))} => uu I τ lam M i) Finset.univ
      (fun i => (v i : Bq)) :=
    indP_of_isEmpty _ fun c hc i _ =>
      linearIndependent_iff'.mp hli Finset.univ c hc i (Finset.mem_univ _)
  have hindK := indP_R h0 (Empty.elim : Empty → Bq) Finset.univ (fun i => (v i : Bq)) hind0
  have hbK : ∀ μ ∈ (Finset.univ : Finset (Fin (Module.finrank k (productsLe k (coord I) m)))),
      (pi h0 ∘ fun i => (v i : Bq)) μ ∈
        productsLe Kf (coord (RingHom.ker (psi I τ lam M ∅ h0))) m := by
    intro μ _
    have := map_mem_productsLe (K := Kf) (R := Bq)
      (R' := MvPolynomial σ Kf ⧸ RingHom.ker (psi I τ lam M ∅ h0)) (pi h0) (coord I) (v μ).2
    rw [pi_coord] at this
    exact this
  have := hilbert_lower (coord (RingHom.ker (psi I τ lam M ∅ h0)))
    (pi h0 ∘ (Empty.elim : Empty → Bq)) (fun i => i.elim) Finset.univ _ hbK hindK 0
  rw [Finset.card_univ, Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_empty,
    Nat.choose_zero_right, mul_one, zero_add] at this
  exact this

end Family

section Main

variable {k : Type u} [Field k] [Infinite k] {σ : Type v} [Fintype σ]

/-- Lemma A.5, upper bound, over an infinite field. -/
theorem hilbert_upper_prime (I : Ideal (MvPolynomial σ k)) (hI : I.IsPrime) {d : ℕ}
    (hd : dim I = d) (m : ℕ) : (hilb I m : ℚ) ≤ deg I * ((m + d).choose d) := by
  have := hI
  obtain ⟨τ, S, Δ, c, hτs, hSind, hΔ, hb, hU, hdeg, hS⟩ := base I hI hd
  set lam : ℕ → k := ⇑(Infinite.natEmbedding k) with hlamdef
  have hlam : Function.Injective lam := (Infinite.natEmbedding k).injective
  have hF := fam_Fam (M := m + d) (τ := τ) hlam hτs hSind hΔ hb hU hS
  have hcount := count hF (by rw [Finset.card_univ, Fintype.card_fin])
  have h0 : HInj I τ lam (m + d) ∅ := hinj hlam ∅ (by simp) (Finset.card_pos.mp hS) hSind
  have hle := hilb_le_fam h0 m
  have hdeg0 := (rank_D h0 hlam (by simp) hτs hSind hΔ hb hU hS).2
  rw [fam_eq h0] at hcount
  calc (hilb I m : ℚ) ≤ hilb (RingHom.ker (psi I τ lam (m + d) ∅ h0)) m := by exact_mod_cast hle
    _ ≤ deg (RingHom.ker (psi I τ lam (m + d) ∅ h0)) * ((m + d).choose d) := hcount
    _ = deg I * ((m + d).choose d) := by rw [hdeg0, hdeg]

end Main

/-- **Lemma A.5, upper bound** (mult.tex 303–317), as stated in `A152.HilbertUpperStatement`. -/
theorem hilbertUpper (C : Type u) [Field C] (σ : Type v) [Fintype σ] [IsAlgClosed C] :
    HilbertUpperStatement C σ := by
  intro X d hX hd m
  exact hilbert_upper_prime X hX hd m

end

end A173
