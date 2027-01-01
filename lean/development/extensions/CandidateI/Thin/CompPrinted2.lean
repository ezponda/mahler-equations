import CandidateI.Thin.CompPrinted

/-!
# `thinrank_printed`: Proposition `thinrank` from the data of the list tails

Article I-R9, Proposition `thinrank` (`paper/thin.tex`), instantiated with the objects of
`CompPrinted`: `k = k' + 1`, `t = s + r`, `L = (k + 1)d`, `𝒫 = pfSet 𝓔 A L R`, packets `pk`,
operators `(i, μ)` acting by `F_i^μ`, `D_λ = Dlam`, `R_d = dim Y_d` with `Y_d` the span of the
observations of the columns `z^j (y°)^ν (f°)^μ`. Hypotheses: the pairwise conclusion of
`phases_packets_fam` (`hpw`), the supports of the tails, `A ≥ D`, `q ∣ n` on the support of `y°`,
`ζ_i^q = 1`, the range, and the order bound (`hord0`, `hord`).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module PowerSeries

variable {K : Type*} [Field K]

theorem thinrank_printed {s r k' d k t : ℕ} (hk : k = k' + 1) (ht : t = s + r) (hd : 0 < d)
    {α : K} (hα : α ≠ 0) (y : Fin s → K⟦X⟧) (fo : Fin r → K⟦X⟧) (ζ : Fin (k' + 1) → K)
    {q : ℕ} (hq0 : 0 < q) (hζ : ∀ i, ζ i ^ q = 1)
    (Ef : Finset ℕ) (hE0 : 0 < Ef.card) (A Cl : Set ℕ) (hCl : Cl ⊆ A)
    {R : ℕ} {G D J0 : ℝ} (hG : 0 ≤ G) (hDG : 2 * D ≤ G) (hrange : J0 + 2 * D ≤ R)
    (hJR : J0 < R)
    (hpw : ∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums A ((k' + 2) * d), ∀ n' ∈ Sums A ((k' + 2) * d),
      |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ G →
        |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < D ∧ (q : ℤ) ∣ (n : ℤ) - n' ∧
          (n ∈ Sums Cl ((k' + 2) * d) → n' ∈ Sums Cl ((k' + 2) * d) → j + n = j' + n'))
    (hAD : ∀ a ∈ A, D ≤ a)
    (hy : ∀ σ, SuppOn R A (y σ)) (hf : ∀ ρ, SuppOn R A (fo ρ))
    (hyq : ∀ σ n, PowerSeries.coeff n (y σ) ≠ 0 → q ∣ n)
    (hyc : ∀ σ, SuppOn R Cl (y σ))
    (hdc : ∀ p : Fin (k' + 1) × Fin r,
      SuppOn R Cl (rescale (ζ p.1) (fo p.2) - rescale (ζ ⟨0, Nat.succ_pos k'⟩) (fo p.2)))
    (hord0 : ∀ c : ↥Ef × Sym (Option (Fin s)) d → K, c ≠ 0 → ∃ w : ℕ, (w : ℝ) ≤ J0 ∧
      PowerSeries.coeff w (∑ a, c a • (X ^ (a.1 : ℕ) * ynu y a.2)) ≠ 0)
    (hord : ∀ c : (↥Ef × Sym (Option (Fin s)) d) × Sym (Option (Fin k' × Fin r)) d → K, c ≠ 0 →
      ∃ w : ℕ, (w : ℝ) ≤ J0 ∧ PowerSeries.coeff w (∑ m, c m • ((X ^ (m.1.1 : ℕ) * ynu y m.1.2) *
        Dlam (fun i ρ => rescale (ζ i) (fo ρ)) m.2)) ≠ 0)
    {c₀ H G' : ℝ} (hc₀ : 0 ≤ c₀) (hH : 0 ≤ H) (hG' : 0 < G') (hE : c₀ * H / G' ≤ Ef.card) :
    c₀ / (k * (t - r).factorial * (((k - 1) * r).factorial : ℝ) ^ (1 / (k : ℝ))) * (H / G') *
        (d : ℝ) ^ ((t : ℝ) - r / k) ≤
      finrank K (Submodule.span K (Set.range
        fun p : (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d) =>
          ob (pk (pfSet Ef A ((k' + 2) * d) R) G J0) α
            (X ^ (p.1.1 : ℕ) * (ynu y p.1.2 * fmu fo p.2.2)))) := by
  subst hk ht
  classical
  set L := (k' + 2) * d with hL
  set Pf := pfSet Ef A L R with hPf
  set Fent : Fin (k' + 1) → Fin r → K⟦X⟧ := fun i ρ => rescale (ζ i) (fo ρ) with hFent
  obtain ⟨hpack, hiii⟩ := pf_props (R := R) hCl hpw
  have hPfR : ∀ n ∈ Pf, n < R := fun n hn => (mem_pfSet.mp hn).1
  obtain ⟨hsub, _, _, _, _⟩ := pk_props Pf (J0 := J0) hG hDG hpack
  have hFe : ∀ i ρ, SuppOn R A (Fent i ρ) := fun i ρ => suppOn_rescale _ (hf ρ)
  have hFo : ∀ o : Fin (k' + 1) × Expo r d, SuppOn R (Sums A d) (Fop Fent o) := fun o =>
    suppOn_mono (sums_mono_len o.2.2) (suppOn_prod Finset.univ (Fent o.1) (hFe o.1) _)
  have hLl : ∀ l < k' + 1, (l + 1) * d + d ≤ L := by
    intro l hl
    rw [hL]
    have := Nat.mul_le_mul_right d (show l + 2 ≤ k' + 2 by omega)
    rw [Nat.add_mul] at this ⊢
    nlinarith
  refine thinrank_packets Pf hα (Nat.succ_pos k') hG hDG hpack hPfR hrange hJR
    (fun l => Vlev (d := d) Ef y Fent l)
    (fun l => {m | ∃ j ∈ Ef, ∃ n ∈ Sums A ((l + 1) * d), m = j + n}) (Fop Fent)
    (fun _ => Sums A d) {m | ∃ j ∈ Ef, ∃ n ∈ Sums A L, m = j + n}
    (fun _ e he => sums_zero_or_ge hAD he) ?hsum ?hQ ?hPl (fun o => hFo o)
    (fun l _ B hB => Vlev_supp Ef y Fent hy hFe l hB) (fun o l _ B hB => Vlev_mul Ef y Fent o l hB)
    (fun a : ↥Ef × Sym (Option (Fin s)) d => (a.1 : ℕ)) (fun a => ynu y a.2) ?hV0
    (fun o => fmu fo o.2) (fun o => o.1) ζ (fun o => Fop_eq_rescale fo ζ o)
    (fun i => rho (Rep (pk Pf G J0) Ef A L) (ζ i))
    (Submodule.span K (Set.range
      fun p : (↥Ef × Sym (Option (Fin s)) d) × (Fin (k' + 1) × Expo r d) =>
        ob (pk Pf G J0) α (X ^ (p.1.1 : ℕ) * (ynu y p.1.2 * fmu fo p.2.2))))
    (fun i' a => rescale_ynu y (hζ i') hyq a.2) (fun o a => Submodule.subset_span ⟨(a, o), rfl⟩)
    ?hrep (Dlam Fent) (fun lm => Dlam_mem_words Fent lm) hord0 hord
    {m | ∃ j ∈ Ef, ∃ n ∈ Sums Cl L, m = j + n} ?hcl0 ?hcl ?hQcl hiii (Nat.le_add_left r s) hd
    hE0 ?hΓ ?hΛ hc₀ hH hG' hE
  case hsum =>
    rintro o l hl e he _ ⟨j, hj, n, hn, rfl⟩
    exact ⟨j, hj, e + n, sums_mono_len (by have := hLl l hl; omega) (sums_add he hn), by ring⟩
  case hQ =>
    rintro m hm hmR
    exact mem_pfSet.mpr ⟨hmR, hm⟩
  case hPl =>
    rintro l hl m ⟨j, hj, n, hn, rfl⟩ hmR
    exact mem_pfSet.mpr ⟨hmR, j, hj, n, sums_mono_len (by have := hLl l hl; omega) hn, rfl⟩
  case hV0 =>
    unfold Vlev
    congr 1
    ext x
    constructor
    · rintro ⟨j, hj, ν, w, hw, rfl⟩
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hw0
      exact ⟨(⟨j, hj⟩, ν), by simp⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.1.2, a.2, [], le_refl _, by simp⟩
  case hrep =>
    intro o a c n hn hcoef
    have hZ : ∀ b : ↥Ef × Sym (Option (Fin s)) d, SuppOn R (Sums A L) (ynu y b.2 * fmu fo o.2) := by
      intro b
      refine suppOn_mono ?_ (suppOn_mul (suppOn_ynu y hy b.2) (suppOn_fmu fo hf o.2))
      rintro _ ⟨x, hx, z, hz, rfl⟩
      exact sums_mono_len (by have := hLl 0 (Nat.succ_pos k'); omega) (sums_add hx hz)
    exact hrep_of_supp Pf Ef hG hDG hpack
      (fun j hj j' hj' n hn n' hn' h => (hpw j hj j' hj' n hn n' hn' h).2.1) hq0
      (fun b : ↥Ef × Sym (Option (Fin s)) d => (b.1 : ℕ)) (fun b => b.1.2)
      (fun b => ynu y b.2 * fmu fo o.2) (ζ o.1) (hζ o.1) hZ
      (fun c n hn => hPfR n (hsub c n hn)) a c n hn hcoef
  case hcl0 =>
    intro a
    refine suppOn_mono ?_ (suppOn_mul (suppOn_X_pow (K := K) R (a.1 : ℕ)) (suppOn_ynu y hyc a.2))
    rintro _ ⟨j', hj', n, hn, rfl⟩
    have hjj : j' = (a.1 : ℕ) := hj'
    exact ⟨j', hjj ▸ a.1.2, n, sums_mono_len (by rw [hL]; nlinarith) hn, rfl⟩
  case hcl =>
    intro m
    have hDl : SuppOn R (Sums Cl d) (Dlam Fent m.2) :=
      suppOn_mono (sums_mono_len (diffSet_card_le m.2))
        (suppOn_mprod (fun p : Fin (k' + 1) × Fin r => Fent p.1 p.2 - Fent ⟨0, Nat.succ_pos k'⟩ p.2)
          hdc (diffSet m.2))
    refine suppOn_mono ?_ (suppOn_mul (suppOn_mul (suppOn_X_pow (K := K) R (m.1.1 : ℕ))
      (suppOn_ynu y hyc m.1.2)) hDl)
    rintro _ ⟨_, ⟨j', hj', n1, hn1, rfl⟩, n2, hn2, rfl⟩
    have hjj : j' = (m.1.1 : ℕ) := hj'
    refine ⟨j', hjj ▸ m.1.1.2, n1 + n2,
      sums_mono_len (by rw [hL]; nlinarith) (sums_add hn1 hn2), by ring⟩
  case hQcl =>
    rintro m ⟨j, hj, n, hn, rfl⟩ hmR
    exact mem_pfSet.mpr ⟨hmR, j, hj, n, sums_mono hCl hn, rfl⟩
  case hΓ =>
    rw [Fintype.card_prod, Fintype.card_coe, card_sym_option, Nat.add_sub_cancel]
  case hΛ =>
    rw [Sym.card_sym_eq_choose, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    simp only [Nat.succ_sub_one]
    congr 1
    omega

end CandidateI.Thin.Comp
