import CandidateI.Thin.FinalCount
import CandidateI.Thin.FinalClose
import CandidateI.Trace.RankList

/-!
# Article I, Section 9: the choices of the table, for the proof of Lemma 9.13

The three ingredients of the proof of Lemma 9.13 for every choice that the table "Order of choices" allows:

* `count_every`: the entropy count of the auxiliary boxes with the printed constant `C = c_α + 1`, for every number field `E`
  containing `α` and every `a_α ≥ 1` with `a_α α` integral;
* `series_every`: the prefixes and tails over every number field `E` that contains a finite set depending on the list and on `α`;
* `rank_every`: Proposition 9.12 for the `q = p^e` and `c` of every choice of rotations (`RankList.Choice`).
No external input is used.
-/

set_option autoImplicit false

namespace CandidateI.Sections
noncomputable section

section Count
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField Filter
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Thin.Comp CandidateI.Thin.Arith
open scoped Classical PowerSeries

/-- `CandidateI.Thin.Final.countShape` with the constant `C = c_α + 1`. -/
theorem count_every {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    (B : Fin a ⊕ Fin r → L → RowRing S) (α : K) (E : IntermediateField ℚ K) [NumberField E] (αE : E) (aα : ℕ)
    (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * αE)) :
    ∀ (F : Type) [NormedField F] [CompleteSpace F] (φ : K →+* F), LocalNorm φ → ‖φ α‖ < 1 →
      ∀ d u : ℕ, 0 < d → u ≤ d → ∀ ρ : ℝ, 0 < ρ → ∃ K₃ : ℝ, 0 ≤ K₃ ∧ ∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℕ in atTop, ∀ (τy : Fin a → E) (τf : Fin r → E) (Qt : ℕ), 0 < Qt →
          Real.log Qt ≤ δ * H →
          (∀ σ, IsIntegral ℤ ((Qt : E) * τy σ) ∧ house ((Qt : E) * τy σ) ≤ Real.exp (δ * H)) →
          (∀ σ, IsIntegral ℤ ((Qt : E) * τf σ) ∧ house ((Qt : E) * τf σ) ≤ Real.exp (δ * H)) →
            CountAt hs B φ α E αE d u (calpha aα αE + 1) ρ ε K₃ H τy τf := by
  obtain ⟨c, hc0, final⟩ := countAt_of_house E
  have cα0 := calpha_nonneg αE haα
  obtain ⟨C, eC⟩ : ∃ C : ℝ, C = calpha aα αE + 1 := ⟨_, rfl⟩
  have hC : 0 ≤ C := by linarith
  rw [← eC]
  intro F _ _ φ _ _ d u hd hu ρ hρ
  obtain ⟨Kb, hKb, boxes⟩ := box_exists E (resE φ E) (valXi hs B φ α) (2 * d)
  refine ⟨C + 2 + Real.log (2 * Kb + 1), add_nonneg (by linarith) (Real.log_nonneg (by linarith)),
    fun ε hε => ⟨1 / (2 * (d : ℝ)), by positivity, ?_⟩⟩
  obtain ⟨n₁, en₁⟩ : ∃ n₁ : ℕ, n₁ = (Fintype.card (Fin a ⊕ Fin r) + u).choose u := ⟨_, rfl⟩
  obtain ⟨n₂, en₂⟩ : ∃ n₂ : ℕ, n₂ = (Fintype.card (Fin a ⊕ Fin r) + 2 * d).choose (2 * d) :=
    ⟨_, rfl⟩
  obtain ⟨M, eM⟩ : ∃ M : ℝ, M = n₁ * (n₂ * Kb) := ⟨_, rfl⟩
  have hM : 0 ≤ M := by
    rw [eM]
    positivity
  have big := tendsto_natCast_atTop_atTop.eventually ((poly_exp
    (((Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Expo r d) : ℕ) : ℝ) * 4 ^ d) ρ).and
    ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_ge_atTop (Real.log (2 * c * (M + 1) + 1) / ε))))
  filter_upwards [big] with H ⟨hexp, H1, hHε⟩
  intro τy τf Qt hQt hQtl hy hf
  refine final hs B φ α αE d u C ρ ε _ H τy τf
    ⟨aα ^ H * Qt ^ (2 * d), Nat.mul_pos (pow_pos haα _) (pow_pos hQt _), ?_, ?_⟩
  · have p1 : ((aα : ℝ) ^ H) ≠ 0 := (pow_pos (by exact_mod_cast haα) _).ne'
    have p2 : ((Qt : ℝ) ^ (2 * d)) ≠ 0 := (pow_pos (by exact_mod_cast hQt) _).ne'
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.log_mul p1 p2, Real.log_pow, Real.log_pow]
    have h1 : Real.log aα ≤ calpha aα αE := le_add_of_nonneg_right (le_max_left _ _)
    have h2 : ((2 * d : ℕ) : ℝ) * Real.log Qt ≤ H := by
      calc ((2 * d : ℕ) : ℝ) * Real.log Qt ≤ ((2 * d : ℕ) : ℝ) * (1 / (2 * (d : ℝ)) * H) :=
            mul_le_mul_of_nonneg_left hQtl (Nat.cast_nonneg _)
        _ = H := by rw [mul_comm, half_scale hd]
    rw [eC]
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) H)]
  intro R₀ hdeg hdegu
  obtain ⟨D, eD⟩ : ∃ D : ℕ, D = 2 * d - R₀.totalDegree := ⟨_, rfl⟩
  have hDd : D + R₀.totalDegree = 2 * d := by omega
  obtain ⟨b, eb⟩ : ∃ b : ℕ, b = ⌊Real.exp ((C + 2) * H)⌋₊ := ⟨_, rfl⟩
  have hb1 : (b : ℝ) ≤ Real.exp ((C + 2) * H) := eb ▸ Nat.floor_le (Real.exp_pos _).le
  have hb2 : Real.exp ((C + 2) * H) ≤ b + 1 := eb ▸ (Nat.lt_floor_add_one _).le
  obtain ⟨V, inj, val, degV, coefV, supV⟩ := boxes D (by omega) b
  refine ⟨_, b, V, Kb * b, (M + 1) * Real.exp (ell R₀) * Real.exp ((C + 2) * H), inj, val, ?_, ?_,
    ?_, by positivity, ?_, ?_⟩
  · have h1 : 2 * (Kb * b) ≤ (2 * Kb + 1) * Real.exp ((C + 2) * H) := by
      have := mul_le_mul_of_nonneg_left hb1 hKb
      nlinarith [Real.exp_pos ((C + 2) * H)]
    refine h1.trans ?_
    have p : 0 < 2 * Kb + 1 := by linarith
    rw [add_mul (C + 2), Real.exp_add, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc 2 * Kb + 1 = Real.exp (Real.log (2 * Kb + 1)) := (Real.exp_log p).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_right (Real.log_nonneg (by linarith)) H1)
  · have h : (Fintype.card (Fin a ⊕ Fin r) + D).choose D =
        (a + r + 2 * d - R₀.totalDegree).choose (a + r) := by
      rw [← Nat.choose_symm_add, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      congr 1
      omega
    rw [h, Nat.cast_mul]
  · rw [Real.le_log_iff_exp_le (by positivity)]
    exact hb2
  · refine size_X hc0 hM (ell_nonneg R₀) (by positivity) ?_
    rw [div_le_iff₀ hε] at hHε
    linarith
  intro Ef hEf N sel hsel f hfm
  obtain ⟨z, -, rfl⟩ := mem_image.mp hfm
  obtain ⟨psiI, psiX⟩ := psi_part hd haα hint hρ.le hexp hQt hQtl hy hf hEf sel hsel z.1
  obtain ⟨cofI, cofX⟩ := cof_part hdegu (show D ≤ 2 * d by omega) (by positivity) (coefV z.2)
    (supV z.2)
  rw [← en₁, ← en₂] at cofX
  constructor
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (psi_degree _ _ _ _ _ _ _ _) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.map (algebraMap (𝓞 E) E) R₀).totalDegree ≤ R₀.totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    have h2 := degV z.2
    omega
  · intro mm
    refine ⟨IntC_sub psiI cofI mm, ?_⟩
    refine (house_coeff_le_l1 _ mm).trans ((l1_sub _ _).trans ?_)
    have h1 : Real.exp ((C + 2) * H) ≤ Real.exp (ell R₀) * Real.exp ((C + 2) * H) :=
      le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp (ell_nonneg R₀))
    have h2 : Real.exp ((calpha aα αE + 2) * H) ≤ Real.exp ((C + 2) * H) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have h3 : (n₁ : ℝ) * Real.exp (ell R₀) * (n₂ * (Kb * b)) ≤
        M * (Real.exp (ell R₀) * Real.exp ((C + 2) * H)) := by
      calc (n₁ : ℝ) * Real.exp (ell R₀) * (n₂ * (Kb * b)) =
            M * (Real.exp (ell R₀) * b) := by rw [eM]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ Real.exp ((calpha aα αE + 2) * H) + n₁ * Real.exp (ell R₀) * (n₂ * (Kb * b)) :=
          add_le_add psiX cofX
      _ ≤ Real.exp (ell R₀) * Real.exp ((C + 2) * H) +
          M * (Real.exp (ell R₀) * Real.exp ((C + 2) * H)) := add_le_add (h2.trans h1) h3
      _ = _ := by ring

/-- `CandidateI.Thin.Final.seriesShape_of_count` for every number field `E` containing a finite set `s`, which depends
on the list and on `α` only, and every `a_α`, with `C = c_α + 1`. -/
theorem series_every {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    {B : Fin a ⊕ Fin r → L → RowRing S} (reg : ∀ j l, RegularOperator S (B j l)) (α : K) :
    ∃ s : Finset K, ∀ (E : IntermediateField ℚ K) [NumberField E], (s : Set K) ⊆ E →
      ∀ (αE : E) (aα : ℕ), (αE : K) = α → 0 < aα → IsIntegral ℤ ((aα : E) * αE) →
      ∀ (F : Type) [NormedField F] [CompleteSpace F] (φ : K →+* F), LocalNorm φ → ‖φ α‖ < 1 →
      ∀ d u : ℕ, 0 < d → u ≤ d → ∀ J ρ : ℝ, 1 ≤ J → 0 < ρ →
        ∃ (KT K₃ : ℝ) (e : ℕ), 0 ≤ KT ∧ 0 ≤ K₃ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
          ∃ (yE : Fin a → E⟦X⟧) (fE : Fin r → E⟦X⟧) (τy : Fin a → E) (τf : Fin r → E) (QT : ℕ)
            (hT Bv : ℝ), SeriesAt hs B φ α E αE J KT e H yE fE τy τf QT hT Bv ∧
              CountAt hs B φ α E αE d u (calpha aα αE + 1) ρ ε K₃ H τy τf := by
  obtain ⟨s₁, tails⟩ := tail_data hs reg
  obtain ⟨s₂, vals⟩ := prefix_data hs reg α
  refine ⟨s₁ ∪ s₂, fun E _ sub αE aα eα haα hint => ?_⟩
  have sub₁ : (s₁ : Set K) ⊆ E := fun x hx => sub (mem_coe.mpr (mem_union_left _ hx))
  have sub₂ : (s₂ : Set K) ⊆ E := fun x hx => sub (mem_coe.mpr (mem_union_right _ hx))
  have cnt := count_every hs B α E αE aα haα hint
  obtain ⟨KT, e, hKT, td⟩ := tails E sub₁
  intro F _ _ φ ln lt d u hd hu J ρ hJ hρ
  obtain ⟨K₃, hK₃, cnt'⟩ := cnt F φ ln lt d u hd hu ρ hρ
  refine ⟨KT, K₃, e, hKT, hK₃, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, cnt''⟩ := cnt' ε hε
  filter_upwards [td J hJ, vals E sub₂ F φ lt δ hδ, cnt'', eventually_ge_atTop 1]
    with H ⟨y, QT, hT, ym, QT1, QTl, hT1, hTl, yd, yp⟩ ⟨τ, Qt, hQt, Qtl, ht, tv⟩ hcnt H1
  have lH : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast H1)
  have ev : ∀ j, valXi hs B φ α j - resE φ E (τ j) = evalA (resE φ E) αE (y j) := by
    intro j
    rw [tv j, evalA]
    refine tsum_congr fun n => ?_
    rw [← ym j, placeTerm, PowerSeries.coeff_map, ← eα]
    rfl
  exact ⟨fun σ => y (Sum.inl σ), fun ρ => y (Sum.inr ρ), fun σ => τ (Sum.inl σ),
    fun ρ => τ (Sum.inr ρ), QT, hT, 1,
    ⟨fun σ => ym _, fun ρ => ym _, QT1, QTl, hT1, hTl, le_rfl,
      Real.one_le_exp (mul_nonneg hKT lH), fun σ => yd _, fun ρ => yd _, fun σ => yp F φ ln _,
      fun ρ => yp F φ ln _, fun σ => ev _, fun ρ => ev _⟩,
    hcnt _ _ Qt hQt Qtl (fun σ => ht _) (fun ρ => ht _)⟩

end Count

section Rank
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset Filter
open CandidateI.Thin CandidateI.Thin.Comp CandidateI.Thin.Final CandidateI.Thin.Fam
open scoped Classical

/-- `CandidateI.Thin.Comp.rankShape_of_adapted` for the rotations, `q = p^e` and `c` of every `RankList.Choice`. -/
theorem rank_every {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    {B : Fin a ⊕ Fin r → L → RowRing S} {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B)
    {α : K} (hα : α ≠ 0) {g : ℕ} (xt : Fin g → S → ℝ)
    (htr : limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt)
    {gs : Fin (r + 1) → Rot p} {e : ℕ} {c : ℝ} (choice : CandidateI.Trace.RankList.Choice hs B gs e c) :
    ∀ d : ℕ, 0 < d → ∃ J₀ : ℝ, ∀ J : ℝ, J₀ < J → ∀ N : ℕ, 0 < N → ∀ τ ν κ : ℕ → ℝ,
      FamChoice S (listSupport B) ⟨p, hp⟩ xt c N τ ν κ → ∀ σ η : ℝ, 0 < σ → 0 < η → η < 1 / 10 →
      (400 * (4 * (((r + 2) * d : ℕ) : ℝ) + 1) * ((p ^ e : ℕ) : ℝ) / η) ^ 2 ≤ N →
      ∀ᶠ H : ℝ in atTop,
        (∀ j : Fin N, NRAt σ H (fun i => Dfun S (bprime S ⟨p, hp⟩ xt (ν j) (τ j) (κ j) i) (Real.log H))) →
          RankAt hs B α (p ^ e) d J η H := by
  have hpre := prefixShape hs ad.regular
  have hζ := choice.root
  have hg := choice.tuple
  have hc0 := choice.c_pos
  obtain ⟨cy, Cy, hcy, hF2, rfl⟩ := choice.share
  intro d hd
  have hC : (0 : ℝ) < ((a + r * r + 1) * (2 * (2 * d)) : ℕ) := by
    have : 0 < (a + r * r + 1) * (2 * (2 * d)) := Nat.mul_pos (Nat.succ_pos _) (by omega)
    exact_mod_cast this
  have hev : ∀ᶠ H : ℝ in atTop, ∃ x : Polynomial K × (Fin a ⊕ (Fin r × Fin r) → Polynomial K) × ℕ,
      x.1.eval 0 ≠ 0 ∧ x.1.natDegree ≤ x.2.2 ∧ (∀ i, (x.2.1 i).natDegree ≤ x.2.2) ∧
      (∀ i, (x.1 : Series) * gT (fun σ => action hs (B (Sum.inl σ)) -
          tailB (symExp hs (B (Sum.inl σ))) (Bscale S H))
        (fun ρ => action hs (B (Sum.inr ρ)) -
          tailB ((symExp hs (B (Sum.inr ρ))).mono (symSupport_sub B (Sum.inr ρ))) (Bscale S H))
        (fun i => rootVal p (gs i)) i = (x.2.1 i : Series)) ∧
      ((x.2.2 * (2 * d) : ℕ) : ℝ) ≤ H := by
    filter_upwards [hpre (1 / (((a + r * r + 1) * (2 * (2 * d)) : ℕ) : ℝ)) (one_div_pos.mpr hC)]
      with H hH
    obtain ⟨D, N, m, h0, hdm, hnm, hDN, hmH⟩ := hH
    obtain ⟨Dp, Np, e0, e1, e2, e3⟩ := pre_gT gs
      (fun σ => action hs (B (Sum.inl σ)) - tailB (symExp hs (B (Sum.inl σ))) (Bscale S H))
      (fun ρ => action hs (B (Sum.inr ρ)) -
        tailB ((symExp hs (B (Sum.inr ρ))).mono (symSupport_sub B (Sum.inr ρ))) (Bscale S H))
      D (fun σ => N (Sum.inl σ)) (fun ρ => N (Sum.inr ρ)) m h0 hdm (fun σ => hnm _)
      (fun ρ => hnm _) (fun σ => hDN (Sum.inl σ)) (fun ρ => hDN (Sum.inr ρ))
    refine ⟨(Dp, Np, (a + r * r + 1) * (2 * m)), e0, e1, e2, e3, ?_⟩
    have hm : (m : ℝ) * ((a + r * r + 1) * (2 * (2 * d)) : ℕ) ≤ H := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hC] at hmH
      exact hmH
    have he : (((a + r * r + 1) * (2 * m) * (2 * d) : ℕ) : ℝ) =
        (m : ℝ) * ((a + r * r + 1) * (2 * (2 * d)) : ℕ) := by
      push_cast; ring
    show (((a + r * r + 1) * (2 * m) * (2 * d) : ℕ) : ℝ) ≤ H
    rw [he]
    exact hm
  obtain ⟨X, hX⟩ := choose_eventually hev
  obtain ⟨J₀, hJ₀⟩ := thinrank_tails S hs (listSupport_smooth hs B) ⟨p, hp⟩ xt htr
    (k' := r) (k := r + 1) (t := a + r) (e := e) (q := p ^ e) (c := min (1 / 2) (cy / 2))
    rfl rfl hd hα (fun i => rootVal p (gs i)) rfl hζ hc0 (min_le_left _ _) hcy
    (min_le_right _ _) (fun σ => action hs (B (Sum.inl σ))) (fun ρ => action hs (B (Sum.inr ρ)))
    hg (fun σ => symSupport_sub B (Sum.inl σ)) (fun σ => symExp hs (B (Sum.inl σ)))
    (fun ρ => (symExp hs (B (Sum.inr ρ))).mono (symSupport_sub B (Sum.inr ρ))) hF2
    (fun H => (X H).1) (fun H => (X H).2.1) (fun H => (X H).2.2) hX
  refine ⟨J₀, fun J hJ N hN τ ν κ hF σ η hσ hη hη' hNL => ?_⟩
  filter_upwards [hJ₀ J hJ N hN τ ν κ hF σ η hσ hη hη' hNL] with H hH hNR
  obtain ⟨Ef, h1, -, h4, h3⟩ := hH hNR
  exact ⟨Ef, Fam.clean S (listSupport B) ⟨p, hp⟩ (p ^ e) (min (1 / 2) (cy / 2)) J H, h1,
    Comp.clean_sub_wit S _ _ _ _ _ _, h4, h3⟩

end Rank

end
end CandidateI.Sections
