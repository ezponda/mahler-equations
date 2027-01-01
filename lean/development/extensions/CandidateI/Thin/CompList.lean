import CandidateI.Thin.CompFinal2

/-!
# The adapted basis as combinations of the list; `thinrank_list`

Article I-R9, Section `thinplan`, paragraph "The adapted basis" (`paper/thin.tex`): the functions
`𝐲`, `𝐟` lie in the `K`-span of the list. Dilation expansions pass to `K`-linear combinations with
the same support set (`DilExp.comb`), the tail of a combination is the combination of the tails
(`tailB_comb`), and an expansion over `T` is one over its own support `supp E ⊆ T`
(`DilExp.restrict`), on which (F2) is stated.

`thinrank_list`: Proposition `thinrank` for `𝐲 = A·𝐅`, `𝐟 = B·𝐅` with `𝐅` the functions of the list
having dilation expansions over the support set `T` of the list (the set whose limiting support
has finite trace at `p`). Using the support set of the list for the witnesses avoids comparing
it with the support set of the adapted basis (Lemma `thininv` gives equal limiting supports;
it is not needed here).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module PowerSeries Filter Topology Real ArticleI
open CandidateI.Thin.Fam

section General

variable {K : Type*} [Field K]

/-- Dilation expansions pass to finite `K`-linear combinations, with the same support set. -/
noncomputable def DilExp.comb {T : Set ℕ} {ι : Type*} [Fintype ι] {F : ι → K⟦X⟧}
    (E : ∀ i, DilExp T (F i)) (a : ι → K) : DilExp T (∑ i, a i • F i) where
  term s := ∑ i, a i • (E i).term s
  term_supp s n h := by
    rw [map_sum] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [map_smul, smul_eq_mul] at hi
    exact (E i).term_supp s n (right_ne_zero_of_mul hi)
  coeff_eq n hn := by
    have h1 : ∀ i, a i * coeff n (F i) = ∑ s ∈ n.divisors, a i * coeff n ((E i).term s) :=
      fun i => by rw [(E i).coeff_eq n hn, Finset.mul_sum]
    simp only [map_sum, map_smul, smul_eq_mul, h1]
    exact Finset.sum_comm

/-- The tail of a combination is the combination of the tails. -/
theorem tailB_comb {T : Set ℕ} {ι : Type*} [Fintype ι] {F : ι → K⟦X⟧}
    (E : ∀ i, DilExp T (F i)) (a : ι → K) (B : ℝ) :
    tailB (DilExp.comb E a) B = ∑ i, a i • tailB (E i) B := by
  ext n
  simp only [tailB, DilExp.comb, coeff_mk, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- The support of an expansion: the dilations whose term is not zero. -/
def DilExp.supp {T : Set ℕ} {F : K⟦X⟧} (E : DilExp T F) : Set ℕ :=
  {s | ∃ n, coeff n (E.term s) ≠ 0}

theorem DilExp.supp_sub {T : Set ℕ} {F : K⟦X⟧} (E : DilExp T F) : E.supp ⊆ T :=
  fun s ⟨n, hn⟩ => (E.term_supp s n hn).1

/-- An expansion over `T` is an expansion over its own support. -/
def DilExp.restrict {T : Set ℕ} {F : K⟦X⟧} (E : DilExp T F) : DilExp E.supp F where
  term := E.term
  term_supp s n h := ⟨⟨n, h⟩, (E.term_supp s n h).2⟩
  coeff_eq := E.coeff_eq

/-- An expansion over `T` is an expansion over any larger set. -/
def DilExp.mono {T T' : Set ℕ} (h : T ⊆ T') {F : K⟦X⟧} (E : DilExp T F) : DilExp T' F where
  term := E.term
  term_supp s n hn := ⟨h (E.term_supp s n hn).1, (E.term_supp s n hn).2⟩
  coeff_eq := E.coeff_eq

theorem tailB_mono {T T' : Set ℕ} (h : T ⊆ T') {F : K⟦X⟧} (E : DilExp T F) (B : ℝ) :
    tailB (E.mono h) B = tailB E B := rfl

theorem tailB_restrict {T : Set ℕ} {F : K⟦X⟧} (E : DilExp T F) (B : ℝ) :
    tailB E.restrict B = tailB E B := rfl

end General

/-- **Proposition `thinrank` for the adapted basis of a list.** The list `𝐅 : Fin t₀ → K⟦z⟧` has
dilation expansions over its support set `T`; `𝐲 = A·𝐅`, `𝐟 = B·𝐅`. The tails are the
combinations of the tails of the list at `B = H/M^{|S|+2}`. Remaining hypotheses: the trace data
of `T`, `TupleInput` for (`thintuple`), (F2) on the supports of the expansions of `𝐲`, and the
rationality of the prefixes (`hpre`). -/
theorem thinrank_list (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) {T : Set ℕ} (hT : Smooth S T)
    (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (htr : limSupport S T ∩ {y | y pS = 0} = Set.range xt)
    {s r k' d k t t₀ : ℕ} (hk : k = k' + 1) (ht : t = s + r) (hd : 0 < d)
    {α : K} (hα : α ≠ 0) (ζ : Fin (k' + 1) → K) {e q : ℕ} (hqe : q = (pS : ℕ) ^ e)
    (hζ : ∀ i, ζ i ^ q = 1) {c cy Cy : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 2) (hcy : 0 < cy)
    (hccy : c ≤ cy / 2)
    (F : Fin t₀ → Series) (EF : ∀ i, DilExp T (F i)) (A : Fin s → Fin t₀ → K)
    (Bm : Fin r → Fin t₀ → K)
    (hg : TupleInput S (gT (fun σ => ∑ i, A σ i • F i) (fun ρ => ∑ i, Bm ρ i • F i) ζ))
    (hF2 : ∀ σ, ∀ u ∈ (DilExp.comb EF (A σ)).supp,
      cy * Real.log u - Cy ≤ (u.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ))
    (Dp : ℝ → Polynomial K) (Np : ℝ → Fin s ⊕ (Fin k' × Fin r) → Polynomial K) (mp : ℝ → ℕ)
    (hpre : ∀ᶠ H : ℝ in atTop, (Dp H).eval 0 ≠ 0 ∧ (Dp H).natDegree ≤ mp H ∧
      (∀ i, (Np H i).natDegree ≤ mp H) ∧
      (∀ i, (Dp H : Series) * gT
        (fun σ => ∑ j, A σ j • F j - ∑ j, A σ j • tailB (EF j) (Bscale S H))
        (fun ρ => ∑ j, Bm ρ j • F j - ∑ j, Bm ρ j • tailB (EF j) (Bscale S H)) ζ i =
          (Np H i : Series)) ∧
      ((mp H * (2 * d) : ℕ) : ℝ) ≤ H) :
    ∃ J₀ : ℝ, ∀ J : ℝ, J₀ < J → ∀ N : ℕ, 0 < N → ∀ τ ν κ : ℕ → ℝ,
      FamChoice S T pS xt c N τ ν κ → ∀ σ η : ℝ, 0 < σ → 0 < η → η < 1 / 10 →
      (400 * (4 * (((k' + 2) * d : ℕ) : ℝ) + 1) * q / η) ^ 2 ≤ N →
      ∀ᶠ H : ℝ in atTop,
        (∀ j : Fin N, NRAt σ H (fun i => Dfun S (bprime S pS xt (ν j) (τ j) (κ j) i)
          (Real.log H))) →
        ∃ Ef : Finset ℕ, (∀ j ∈ Ef, (j : ℝ) ≤ H) ∧
          9 / (672 * q * ⌈200 * π * q / η⌉₊) * H / scaleG H ≤ (Ef.card : ℝ) ∧
          (∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums (wit S T J H) ((k' + 2) * d),
            ∀ n' ∈ Sums (wit S T J H) ((k' + 2) * d),
            |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
              |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
                (q : ℤ) ∣ (n : ℤ) - n' ∧
                (n ∈ Sums (clean S T pS q c J H) ((k' + 2) * d) →
                  n' ∈ Sums (clean S T pS q c J H) ((k' + 2) * d) → j + n = j' + n')) ∧
          9 / (672 * q * ⌈200 * π * q / η⌉₊) /
              (k * (t - r).factorial * (((k - 1) * r).factorial : ℝ) ^ (1 / (k : ℝ))) *
              (H / scaleG H) * (d : ℝ) ^ ((t : ℝ) - r / k) ≤
            finrank K (Submodule.span K (Set.range
              fun p : (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d) =>
                ob (pk (pfSet Ef (wit S T J H) ((k' + 2) * d) (⌊2 * J * H⌋₊ + 1))
                    (scaleG H) (J * H)) α
                  (X ^ (p.1.1 : ℕ) *
                    (ynu (fun σ' => ∑ j, A σ' j • tailB (EF j) (Bscale S H)) p.1.2 *
                      fmu (fun ρ => ∑ j, Bm ρ j • tailB (EF j) (Bscale S H)) p.2.2)))) := by
  let y : Fin s → Series := fun σ => ∑ i, A σ i • F i
  let f : Fin r → Series := fun ρ => ∑ i, Bm ρ i • F i
  let Ey : ∀ σ, DilExp ((DilExp.comb EF (A σ)).supp) (y σ) := fun σ =>
    (DilExp.comb EF (A σ)).restrict
  let Efn : ∀ ρ, DilExp T (f ρ) := fun ρ => DilExp.comb EF (Bm ρ)
  have hpre' : ∀ᶠ H : ℝ in atTop, (Dp H).eval 0 ≠ 0 ∧ (Dp H).natDegree ≤ mp H ∧
      (∀ i, (Np H i).natDegree ≤ mp H) ∧
      (∀ i, (Dp H : Series) * gT (fun σ => y σ - tailB (Ey σ) (Bscale S H))
        (fun ρ => f ρ - tailB (Efn ρ) (Bscale S H)) ζ i = (Np H i : Series)) ∧
      ((mp H * (2 * d) : ℕ) : ℝ) ≤ H := by
    filter_upwards [hpre] with H hH
    obtain ⟨h1, h2, h3, h4, h5⟩ := hH
    refine ⟨h1, h2, h3, fun i => ?_, h5⟩
    have e1 : (fun σ => y σ - tailB (Ey σ) (Bscale S H)) =
        fun σ => ∑ j, A σ j • F j - ∑ j, A σ j • tailB (EF j) (Bscale S H) := by
      funext σ
      show ∑ j, A σ j • F j - tailB (DilExp.comb EF (A σ)).restrict (Bscale S H) = _
      rw [tailB_restrict, tailB_comb]
    have e2 : (fun ρ => f ρ - tailB (Efn ρ) (Bscale S H)) =
        fun ρ => ∑ j, Bm ρ j • F j - ∑ j, Bm ρ j • tailB (EF j) (Bscale S H) := by
      funext ρ
      show ∑ j, Bm ρ j • F j - tailB (DilExp.comb EF (Bm ρ)) (Bscale S H) = _
      rw [tailB_comb]
    rw [e1, e2]
    exact h4 i
  obtain ⟨J₀, hJ₀⟩ := thinrank_tails S hS hT pS xt htr hk ht hd hα ζ hqe hζ hc0 hc hcy hccy
    y f hg (fun σ => (DilExp.comb EF (A σ)).supp_sub) Ey Efn hF2 Dp Np mp hpre'
  refine ⟨J₀, fun J hJ N hN τ ν κ hF σ η hσ hη hη' hNL => ?_⟩
  filter_upwards [hJ₀ J hJ N hN τ ν κ hF σ η hσ hη hη' hNL] with H hH hNR
  obtain ⟨Ef, h1, h2, h4, h3⟩ := hH hNR
  refine ⟨Ef, h1, h2, h4, ?_⟩
  have hy : (fun σ' => tailB (Ey σ') (Bscale S H)) =
      fun σ' => ∑ j, A σ' j • tailB (EF j) (Bscale S H) := by
    funext σ'
    show tailB (DilExp.comb EF (A σ')).restrict _ = _
    rw [tailB_restrict, tailB_comb]
  have hf : (fun ρ => tailB (Efn ρ) (Bscale S H)) =
      fun ρ => ∑ j, Bm ρ j • tailB (EF j) (Bscale S H) := by
    funext ρ
    exact tailB_comb EF (Bm ρ) _
  rw [hy, hf] at h3
  exact h3

end CandidateI.Thin.Comp
