import AppendixA.Descent.Glue
import AppendixA.Cut.Statement

/-!
# Run 192 · Theorem A.1 (`mult:explicit`) from Lemmas A.2, A.4 and A.6

Copy of `A163/Estimate.lean` (round 163) in which the premise `hK : ∀ t, KollarStatement …`
is replaced by `hCut : ∀ t, CutStatement …`, and each call `A158.cut (hK t)` by `hCut t`
(the statements of `A158.cut` and `A152.CutStatement` agree). With `A192.cutStatement`, the
cut no longer depends on Kollár.

`A163.Cut192.estimate_of : (∀ t, CutStatement …) → (∀ t, SeparationStatement …) →
CompareStatement E → MultiplicityEstimate`.
-/

noncomputable section

namespace A163.Cut192

open MvPolynomial A152 A158 A160

universe u

/-! ## Numerics of the descent invariant `deg V ≤ C₀^{codim²}` -/

lemma inv_cut {L C0 H H' r : ℕ} (hL : L ≤ C0) (hH : H ≤ C0 ^ (r ^ 2))
    (hH' : H' ≤ L * H * C0 ^ (2 * r)) : H' ≤ C0 ^ ((r + 1) ^ 2) := by
  calc H' ≤ L * H * C0 ^ (2 * r) := hH'
    _ ≤ C0 * C0 ^ (r ^ 2) * C0 ^ (2 * r) := by gcongr
    _ = C0 ^ ((r + 1) ^ 2) := by
        rw [show (r + 1) ^ 2 = 1 + r ^ 2 + 2 * r by ring, pow_add, pow_add, pow_one]

lemma inv_enlarge {K C0 H H' r s : ℕ} (hC : 1 ≤ C0) (hK : K ≤ C0) (hs : s < r)
    (hH : H ≤ C0 ^ (r ^ 2)) (hE : H' * C0 ^ (2 * r * (r - s)) ≤ K * H) :
    H' ≤ C0 ^ (s ^ 2) := by
  obtain ⟨f, rfl⟩ : ∃ f, r = s + (f + 1) := ⟨r - s - 1, by omega⟩
  have hrs : s + (f + 1) - s = f + 1 := by omega
  rw [hrs] at hE
  have h1 : K * H ≤ C0 ^ ((f + 1) ^ 2) * C0 ^ ((s + (f + 1)) ^ 2) := by
    gcongr
    calc K ≤ C0 := hK
      _ = C0 ^ 1 := (pow_one _).symm
      _ ≤ C0 ^ ((f + 1) ^ 2) := Nat.pow_le_pow_right hC (by nlinarith)
  have h2 : C0 ^ ((f + 1) ^ 2) * C0 ^ ((s + (f + 1)) ^ 2) =
      C0 ^ (s ^ 2) * C0 ^ (2 * (s + (f + 1)) * (f + 1)) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hpos : 0 < C0 ^ (2 * (s + (f + 1)) * (f + 1)) := by positivity
  have := hE.trans (h1.trans h2.le)
  exact Nat.le_of_mul_le_mul_right this hpos

lemma not_enlarge_zero {K C0 H H' r : ℕ} (hC : 2 ≤ C0) (hK : K < C0) (hr : 1 ≤ r)
    (hH : H ≤ C0 ^ (r ^ 2)) (hH' : 1 ≤ H') (hE : H' * C0 ^ (2 * r * (r - 0)) ≤ K * H) :
    False := by
  have h1 : C0 ^ (2 * r * r) ≤ K * C0 ^ (r ^ 2) := by
    calc C0 ^ (2 * r * r) = 1 * C0 ^ (2 * r * (r - 0)) := by simp
      _ ≤ H' * C0 ^ (2 * r * (r - 0)) := by gcongr
      _ ≤ K * H := hE
      _ ≤ K * C0 ^ (r ^ 2) := by gcongr
  have h2 : K * C0 ^ (r ^ 2) < C0 ^ (r ^ 2) * C0 ^ (r ^ 2) := by
    have : K < C0 ^ (r ^ 2) := hK.trans_le (by
      calc C0 = C0 ^ 1 := (pow_one _).symm
        _ ≤ C0 ^ (r ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith))
    exact Nat.mul_lt_mul_of_pos_right this (by positivity)
  rw [← pow_add, show r ^ 2 + r ^ 2 = 2 * r * r by ring] at h2
  omega

/-! ## The setting of Theorem A.1 -/

section Setting

variable {E : Type u} [Field E] [IsAlgClosed E]

/-- Varieties of the descent: proper irreducible, with `deg ≤ C₀^{codim²}`. -/
def Good (t C0 : ℕ) (V : Ideal (MvPolynomial (Option (Fin t)) E)) : Prop :=
  V.IsPrime ∧ V ≠ ⊥ ∧ degN V ≤ C0 ^ ((t + 1 - dimN V) ^ 2)

lemma card_opt (t : ℕ) : Fintype.card (Option (Fin t)) = t + 1 := by simp

omit [IsAlgClosed E] in
lemma dimN_lt_card {t : ℕ} {V : Ideal (MvPolynomial (Option (Fin t)) E)} (hV : V.IsPrime)
    (h0 : V ≠ ⊥) : dimN V < t + 1 := by
  have := dimN_lt_of_lt (inferInstance : (⊥ : Ideal (MvPolynomial (Option (Fin t)) E)).IsPrime)
    hV (bot_lt_iff_ne_bot.mpr h0)
  rwa [dimN_bot, card_opt] at this

omit [IsAlgClosed E] in
lemma natCast_mu {t : ℕ} {y : Fin t → PowerSeries E}
    (hy : ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0)
    {V : Ideal (MvPolynomial (Option (Fin t)) E)} (hV : V ≠ ⊥) :
    (((mu (arcOf y) V).toNat : ℕ) : ℕ∞) = mu (arcOf y) V :=
  ENat.natCast_toNat (mu_ne_top hy hV)

/-- One step of the descent (mult.tex 412–447). -/
lemma step_good (hCut : ∀ t, CutStatement E (Option (Fin t)))
    (hS : ∀ t, SeparationStatement E (Option (Fin t))) (hC : CompareStatement E)
    {q t D Δ : ℕ} {y : Fin t → PowerSeries E} {d : Polynomial E}
    {num : Fin t → MvPolynomial (Option (Fin t)) E}
    (hq : 2 ≤ q) (hqE : (q : E) ≠ 0) (ht : 0 < t) (hD : 2 ≤ D) (hΔ : 2 ≤ Δ)
    (hy : ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0)
    (hsys : FiniteSystem q t Δ y d num)
    (V : Ideal (MvPolynomial (Option (Fin t)) E)) (hV : Good t (C0c (t + 1) q Δ D) V)
    (hμ : 1 < (mu (arcOf y) V).toNat) :
    (∃ V', Good t (C0c (t + 1) q Δ D) V' ∧ t + 1 - dimN V' = (t + 1 - dimN V) + 1 ∧
      degN V' ≤ Lc (t + 1) q Δ * degN V * C0c (t + 1) q Δ D ^ (2 * (t + 1 - dimN V)) ∧
      (mu (arcOf y) V).toNat ≤ (t + 1) * (Lc (t + 1) q Δ * degN V *
        C0c (t + 1) q Δ D ^ (2 * (t + 1 - dimN V))) * (mu (arcOf y) V').toNat) ∨
    (∃ E', Good t (C0c (t + 1) q Δ D) E' ∧ t + 1 - dimN E' < t + 1 - dimN V ∧
      degN E' * C0c (t + 1) q Δ D ^ (2 * (t + 1 - dimN V) * ((t + 1 - dimN V) - (t + 1 - dimN E'))) ≤
        Kst (t + 1) * degN V ∧
      (mu (arcOf y) V).toNat ≤ (mu (arcOf y) E').toNat) := by
  obtain ⟨hVp, hV0, hVdeg⟩ := hV
  set arc := arcOf y
  set C0 := C0c (t + 1) q Δ D
  set L := Lc (t + 1) q Δ
  set r := t + 1 - dimN V with hr
  have hdV := dimN_lt_card hVp hV0
  have hr1 : 1 ≤ r := by omega
  have hL1 : 1 ≤ L := by
    simp only [L, Lc]; have := Nat.one_le_pow (t + 1) Δ (by omega); nlinarith
  have hK1 := Kst_pos (t + 1) (by omega)
  have hLC : L ≤ C0 := by
    show L ≤ D * L ^ 2 * Kst (t + 1) ^ 2
    have h1 : L ≤ L ^ 2 := by nlinarith
    have h2 : 1 ≤ Kst (t + 1) ^ 2 := Nat.one_le_pow _ _ hK1
    calc L ≤ 1 * L ^ 2 * 1 := by simpa using h1
      _ ≤ D * L ^ 2 * Kst (t + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) h2
  have hKC : Kst (t + 1) < C0 := by
    show Kst (t + 1) < D * L ^ 2 * Kst (t + 1) ^ 2
    have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
    calc Kst (t + 1) < 2 * Kst (t + 1) ^ 2 := by nlinarith
      _ ≤ D * L ^ 2 * Kst (t + 1) ^ 2 := by gcongr; nlinarith
  have hC2 : 2 ≤ C0 := by omega
  have hμV : (((mu arc V).toNat : ℕ) : ℕ∞) = mu arc V := natCast_mu hy hV0
  have hμ' : (1 : ℕ∞) < mu arc V := by rw [← hμV]; exact_mod_cast hμ
  -- Lemma A.2
  obtain ⟨W, hWp, hWV, hWdim, hWdeg, hWμ⟩ := hC q t Δ y d num hq hqE ht hΔ hy hsys V hVp hV0 hμ'
  have hdW : dimN W = dimN V := by
    rw [dim_eq_dimN hWp, dim_eq_dimN hVp] at hWdim; exact_mod_cast hWdim
  have hW0 : W ≠ ⊥ := by
    rintro rfl
    rw [dimN_bot, card_opt] at hdW; omega
  have hWdegN : degN W ≤ L * degN V := by
    rw [deg_eq_degN hWp, deg_eq_degN hVp] at hWdeg; exact_mod_cast hWdeg
  -- Lemma A.6 with `T = C₀^{2r}`
  have hdvd : cst (Fintype.card (Option (Fin t))) ^ (Fintype.card (Option (Fin t)) + 1) ∣
      C0 ^ (2 * r) := by
    rw [card_opt]
    exact (cst_pow_dvd_C0 (t + 1) q Δ D (by omega)).trans (dvd_pow_self _ (by omega))
  have hdimV : dim V = ((Fintype.card (Option (Fin t)) - r : ℕ) : WithBot ℕ∞) := by
    rw [card_opt, dim_eq_dimN hVp]; congr 2; omega
  have hdimW : dim W = ((Fintype.card (Option (Fin t)) - r : ℕ) : WithBot ℕ∞) := by
    rw [hWdim, hdimV]
  rcases hS t V W r (C0 ^ (2 * r)) hVp hWp hWV.symm (by rw [card_opt]; omega) hdimV hdimW
      (by positivity) hdvd with ⟨G, hGdeg, hG⟩ | ⟨E', s, hEp, hEle, hsr, hEdim, hEdeg⟩
  · -- separator: cut the variety on which `G` does not vanish (Lemma A.4)
    left
    obtain ⟨X, hXp, hX0, hXdim, hXdeg, hXμ, hGX, hGν⟩ : ∃ X : Ideal (MvPolynomial (Option (Fin t)) E),
        X.IsPrime ∧ X ≠ ⊥ ∧ dimN X = dimN V ∧ degN X ≤ L * degN V ∧ mu arc V ≤ mu arc X ∧
        G ∉ X ∧ mu arc V ≤ nu arc G := by
      rcases hG with ⟨hGV, hGW⟩ | ⟨hGW, hGV⟩
      · exact ⟨W, hWp, hW0, hdW, hWdegN, hWμ, hGW, mu_le_nu arc hGV⟩
      · exact ⟨V, hVp, hV0, rfl, Nat.le_mul_of_pos_left _ hL1, le_rfl, hGV,
          hWμ.trans (mu_le_nu arc hGW)⟩
    have hμX : (((mu arc V).toNat : ℕ) : ℕ∞) ≤ mu arc X := hμV ▸ hXμ
    have hνG : (((mu arc V).toNat : ℕ) : ℕ∞) ≤ nu arc G := hμV ▸ hGν
    obtain ⟨X', hX', hX'dim, hX'deg, hX'μ, -⟩ := hCut t arc X G (degN X) (C0 ^ (2 * r))
      ((mu arc V).toNat) hXp (deg_eq_degN hXp) hGX hGdeg (by omega) hμX hνG
    have hX'p : X'.IsPrime := hX'.1.1
    have hX'0 : X' ≠ ⊥ := fun h => hX0 (le_bot_iff.mp (h ▸ le_sup_left.trans hX'.1.2))
    have hdX' : dimN X' + 1 = dimN X := by
      rw [dim_eq_dimN hX'p, dim_eq_dimN hXp] at hX'dim; exact_mod_cast hX'dim
    have hX'degN : degN X' ≤ degN X * C0 ^ (2 * r) := by
      rw [deg_eq_degN hX'p] at hX'deg; exact_mod_cast hX'deg
    have hdeg' : degN X' ≤ L * degN V * C0 ^ (2 * r) :=
      hX'degN.trans (Nat.mul_le_mul_right _ hXdeg)
    refine ⟨X', ⟨hX'p, hX'0, ?_⟩, by omega, hdeg', ?_⟩
    · rw [show t + 1 - dimN X' = r + 1 by omega]
      exact inv_cut hLC hVdeg hdeg'
    · rw [card_opt, ← natCast_mu hy hX'0] at hX'μ
      have h := hX'μ
      norm_cast at h
      calc (mu arc V).toNat ≤ (t + 1) * degN X * C0 ^ (2 * r) * (mu arc X').toNat := h
        _ ≤ (t + 1) * (L * degN V * C0 ^ (2 * r)) * (mu arc X').toNat := by
            rw [mul_assoc (t + 1) (degN X)]
            gcongr
  · -- enlargement (mult.tex 432–447)
    right
    have hdE : dimN E' = t + 1 - s := by
      rw [dim_eq_dimN hEp, card_opt] at hEdim; exact_mod_cast hEdim
    have hEdegN : degN E' * C0 ^ (2 * r * (r - s)) ≤ Kst (t + 1) * degN V := by
      rw [deg_eq_degN hEp, deg_eq_degN hVp, card_opt] at hEdeg
      have e : ((A152.Kst (t + 1) : ℕ) : ℚ) = ((Kst (t + 1) : ℕ) : ℚ) := rfl
      rw [e] at hEdeg
      rw [pow_mul]
      exact_mod_cast hEdeg
    rcases Nat.eq_zero_or_pos s with hs0 | hs0
    · subst hs0
      exact (not_enlarge_zero hC2 hKC hr1 hVdeg (one_le_degN hEp) hEdegN).elim
    · have hE0 : E' ≠ ⊥ := by
        rintro rfl
        rw [dimN_bot, card_opt] at hdE; omega
      have hcodE : t + 1 - dimN E' = s := by omega
      refine ⟨E', ⟨hEp, hE0, ?_⟩, by omega, ?_, ?_⟩
      · rw [hcodE]; exact inv_enlarge (by omega) hKC.le hsr hVdeg hEdegN
      · rw [hcodE]; exact hEdegN
      · have hμE : mu arc V ≤ mu arc E' := by
          rcases hEle with h | h
          · exact mu_anti arc h
          · exact hWμ.trans (mu_anti arc h)
        exact ENat.toNat_le_toNat hμE (mu_ne_top hy hE0)

/-- Start of the descent (mult.tex 409–411): the ambient case of Lemma A.4. -/
lemma start_good (hCut : ∀ t, CutStatement E (Option (Fin t))) {q t D Δ : ℕ}
    {y : Fin t → PowerSeries E} (hDC : D ≤ C0c (t + 1) q Δ D)
    (hy : ∀ P : MvPolynomial (Option (Fin t)) E, P ≠ 0 → germ y P ≠ 0)
    {P : MvPolynomial (Option (Fin t)) E} (hP : P ≠ 0) (hPD : P.totalDegree ≤ D)
    (hpos : 0 < (nu (arcOf y) P).toNat) :
    ∃ V, Good t (C0c (t + 1) q Δ D) V ∧ t + 1 - dimN V = 1 ∧ degN V ≤ D ∧
      (nu (arcOf y) P).toNat ≤ D * (mu (arcOf y) V).toNat := by
  set arc := arcOf y
  set w := (nu arc P).toNat
  have hνP : ((w : ℕ) : ℕ∞) = nu arc P :=
    ENat.natCast_toNat (by rw [Ne, nu, PowerSeries.order_eq_top]; exact hy P hP)
  have hμbot : (w : ℕ∞) ≤ mu arc ⊥ := by
    rw [le_mu_iff]; intro Q hQ; rw [Ideal.mem_bot] at hQ; subst hQ; simp [nu]
  have hbot : (⊥ : Ideal (MvPolynomial (Option (Fin t)) E)).IsPrime := inferInstance
  obtain ⟨X', hX', hdim, hdeg, -, hamb⟩ := hCut t arc ⊥ P 1 D w hbot
    (by rw [deg_bot]; norm_num) (by rwa [Ideal.mem_bot]) hPD hpos hμbot hνP.le
  have hX'p : X'.IsPrime := hX'.1.1
  have hPX : P ∈ X' := hX'.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self P))
  have hX'0 : X' ≠ ⊥ := fun h => hP (by rw [h, Ideal.mem_bot] at hPX; exact hPX)
  have hdX : dimN X' + 1 = t + 1 := by
    rw [dim_eq_dimN hX'p, dim_bot, Nat.card_eq_fintype_card, card_opt] at hdim
    exact_mod_cast hdim
  have hdegN : degN X' ≤ D := by
    rw [deg_eq_degN hX'p] at hdeg; exact_mod_cast (by simpa using hdeg)
  refine ⟨X', ⟨hX'p, hX'0, ?_⟩, by omega, hdegN, ?_⟩
  · rw [show t + 1 - dimN X' = 1 by omega]; simpa using hdegN.trans hDC
  · have h := hamb rfl
    rw [← natCast_mu hy hX'0] at h
    exact_mod_cast h

/-- Dominance (mult.tex 75–78): contact `> 1` forces positive dimension. -/
lemma codim_lt_good {t C0 : ℕ} {y : Fin t → PowerSeries E}
    {V : Ideal (MvPolynomial (Option (Fin t)) E)} (hV : Good t C0 V)
    (hμ : 1 < (mu (arcOf y) V).toNat) : t + 1 - dimN V < t + 1 := by
  by_contra h
  have h0 : dimN V = 0 := by omega
  have := ENat.toNat_le_toNat (mu_le_one_of_dimN_zero y hV.1 h0) ENat.one_ne_top
  simp at this; omega

/-- **Theorem A.1, explicit bound (`mult:explicit`, mult.tex 27–51)**, from Kollár's
Lemma A.3, Lemma A.2 (comparison) and Lemma A.6 (separation). -/
theorem estimate_of (hCut : ∀ t, CutStatement E (Option (Fin t)))
    (hS : ∀ t, SeparationStatement E (Option (Fin t))) (hC : CompareStatement E) :
    MultiplicityEstimate (E := E) := by
  intro q t D Δ y d num hq hqE ht hD hΔ hy hsys n c L Kstar C₀ Bn P hP hPD
  have hL1 : 1 ≤ Lc (t + 1) q Δ := by
    simp only [Lc]; have := Nat.one_le_pow (t + 1) Δ (by omega); nlinarith
  have hK1 := Kst_pos (t + 1) (by omega)
  have hDC : D ≤ C0c (t + 1) q Δ D := by
    show D ≤ D * Lc (t + 1) q Δ ^ 2 * Kst (t + 1) ^ 2
    have h1 : 1 ≤ Lc (t + 1) q Δ ^ 2 := Nat.one_le_pow _ _ hL1
    have h2 : 1 ≤ Kst (t + 1) ^ 2 := Nat.one_le_pow _ _ hK1
    calc D = D * 1 * 1 := by ring
      _ ≤ D * Lc (t + 1) q Δ ^ 2 * Kst (t + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  let S : DescentData (t + 1) D (Lc (t + 1) q Δ) (Kst (t + 1)) (C0c (t + 1) q Δ D) :=
    { Var := {V : Ideal (MvPolynomial (Option (Fin t)) E) // Good t (C0c (t + 1) q Δ D) V}
      codim := fun V => t + 1 - dimN V.1
      deg := fun V => degN V.1
      mu := fun V => (mu (arcOf y) V.1).toNat
      nuP := (nu (arcOf y) P).toNat
      deg_pos := fun V => one_le_degN V.2.1
      codim_le := fun V => Nat.sub_le _ _
      start := fun h => by
        obtain ⟨V, hV, h1, h2, h3⟩ := start_good hCut hDC hy hP hPD h
        exact ⟨⟨V, hV⟩, h1, h2, h3⟩
      codim_lt := fun V h => codim_lt_good V.2 h
      step := fun V h => by
        rcases step_good hCut hS hC hq hqE ht hD hΔ hy hsys V.1 V.2 h with
          ⟨V', hV', h1, h2, h3⟩ | ⟨E', hE', h1, h2, h3⟩
        · exact Or.inl ⟨⟨V', hV'⟩, h1, h2, h3⟩
        · exact Or.inr ⟨⟨E', hE'⟩, h1, h2, h3⟩ }
  have hbound := thmA1_explicit t q Δ D ht hq hΔ hD S
  refine ⟨(germ y P).order.toNat, ?_, PowerSeries.coeff_order (hy P hP)⟩
  exact hbound

end Setting

end A163.Cut192
