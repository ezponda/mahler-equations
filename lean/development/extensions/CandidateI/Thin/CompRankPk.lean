import CandidateI.Thin.CompRank

/-!
# Proposition `thinrank` with the packets built from `𝒫`

Article I-R9, Proposition `thinrank` (`paper/thin.tex`). `thinrank_packets` composes
`thincomp_i_packets` (which gives `ob(F_o A) = T̃_o ob(A)` from the packets) with
`thinrank_abstract`, for the observed packets `pk` of a finite `𝒫` with the property of Lemma
`thinpack`(i) and, for the clean set `𝒬^cl`, the property of Lemma `thinpack`(iii) in pairwise
form (two clean elements of `𝒫` at distance `≤ G` are equal).
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module CandidateI.Petridis PowerSeries

variable {K : Type*} [Field K] {O : Type*} [Fintype O]

theorem thinrank_packets (Pf : Finset ℕ) {α : K} (hα : α ≠ 0) {G D J0 : ℝ} {R k : ℕ}
    (hk : 0 < k) (hG : 0 ≤ G) (hDG : 2 * D ≤ G)
    (hpack : ∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D)
    (hPfR : ∀ n ∈ Pf, n < R) (hrange : J0 + 2 * D ≤ R) (hJR : J0 < R)
    (Vl : ℕ → Submodule K K⟦X⟧) (P : ℕ → Set ℕ) (F : O → K⟦X⟧) (EF : O → Set ℕ) (Q : Set ℕ)
    (hEF : ∀ o, ∀ e ∈ EF o, e = 0 ∨ D ≤ e)
    (hsum : ∀ o, ∀ l < k, ∀ e ∈ EF o, ∀ n ∈ P l, e + n ∈ Q) (hQ : ∀ m ∈ Q, m < R → m ∈ Pf)
    (hPl : ∀ l < k, ∀ n ∈ P l, n < R → n ∈ Pf)
    (hFs : ∀ o, ∀ e < R, PowerSeries.coeff e (F o) ≠ 0 → e ∈ EF o)
    (hA : ∀ l < k, ∀ A ∈ Vl l, ∀ n < R, PowerSeries.coeff n A ≠ 0 → n ∈ P l)
    (hmul : ∀ o, ∀ l < k, ∀ A ∈ Vl l, F o * A ∈ Vl (l + 1))
    {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (j : Γ → ℕ) (Y0 : Γ → K⟦X⟧)
    (hV0 : Vl 0 = Submodule.span K (Set.range fun a => X ^ j a * Y0 a))
    (f : O → K⟦X⟧) (i : O → Fin k) (ζ : Fin k → K) (hF : ∀ o, F o = rescale (ζ (i o)) (f o))
    (ω : Fin k → obsIdx Pf J0 → K) (Ycol : Submodule K (obsIdx Pf J0 → K))
    (hinv : ∀ i' a, rescale (ζ i') (Y0 a) = Y0 a)
    (hcol : ∀ o a, ob (pk Pf G J0) α (X ^ j a * (Y0 a * f o)) ∈ Ycol)
    (hrep : ∀ o a c, ∀ n ∈ pk Pf G J0 c, PowerSeries.coeff n (X ^ j a * (Y0 a * f o)) ≠ 0 →
      ζ (i o) ^ (n - j a) = ω (i o) c)
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (Dl : Λ → K⟦X⟧)
    (hD : ∀ lm, Dl lm ∈ Submodule.span K {y | ∃ w : List O, w.length = k ∧ y = (w.map F).prod})
    (hord0 : ∀ c : Γ → K, c ≠ 0 →
      ∃ w : ℕ, (w : ℝ) ≤ J0 ∧ PowerSeries.coeff w (∑ a, c a • (X ^ j a * Y0 a)) ≠ 0)
    (hord : ∀ c : Γ × Λ → K, c ≠ 0 → ∃ w : ℕ, (w : ℝ) ≤ J0 ∧
      PowerSeries.coeff w (∑ m, c m • ((X ^ j m.1 * Y0 m.1) * Dl m.2)) ≠ 0)
    (Qcl : Set ℕ) (hcl0 : ∀ a, SuppOn R Qcl (X ^ j a * Y0 a))
    (hcl : ∀ m : Γ × Λ, SuppOn R Qcl ((X ^ j m.1 * Y0 m.1) * Dl m.2))
    (hQcl : ∀ n ∈ Qcl, n < R → n ∈ Pf)
    (hiii : ∀ a ∈ Pf, ∀ b ∈ Pf, a ∈ Qcl → b ∈ Qcl → |(a : ℝ) - b| ≤ G → a = b)
    {t r d E : ℕ} (hrt : r ≤ t) (hd : 0 < d) (hE0 : 0 < E)
    (hΓ : Fintype.card Γ = E * (t - r + d).choose d)
    (hΛ : Fintype.card Λ = ((k - 1) * r + d).choose d)
    {c₀ H G' : ℝ} (hc₀ : 0 ≤ c₀) (hH : 0 ≤ H) (hG' : 0 < G') (hE : c₀ * H / G' ≤ E) :
    c₀ / (k * (t - r).factorial * (((k - 1) * r).factorial : ℝ) ^ (1 / (k : ℝ))) * (H / G') *
        (d : ℝ) ^ ((t : ℝ) - r / k) ≤ finrank K Ycol := by
  obtain ⟨hsub, _, hdiam, _, hcover⟩ := pk_props Pf (J0 := J0) hG hDG hpack
  have hDleG : D ≤ G := by
    rcases le_or_gt 0 D with h | h <;> linarith
  have hob := (thincomp_i_packets Pf α hG hDG hpack hPfR hrange Vl P F EF Q hEF hsum hQ hPl hFs hA
    hmul (k := k)).1
  refine thinrank_abstract (pk Pf G J0) hα Vl hk F
    (fun o => Tmap α (F o) R (tauP (pk Pf G J0) Pf)) hob hmul j Y0 hV0 f i ζ hF ω Ycol hinv hcol
    hrep Dl hD (Pf : Set ℕ) hJR (fun c n hn => hPfR n (hsub c n hn)) hcover hord0 hord Qcl hcl0
    hcl hQcl ?_ hrt hd hE0 hΓ hΛ hc₀ hH hG' hE
  intro c a ha b hb haQ hbQ
  exact hiii a (hsub c a ha) b (hsub c b hb) haQ hbQ ((hdiam c b hb a ha).le.trans hDleG)

end CandidateI.Thin.Comp
