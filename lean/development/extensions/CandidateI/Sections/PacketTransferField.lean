import CandidateI.Sections.PacketTransfer
import CandidateI.Trace.TransferField

/-!
# Article I, Lemma 9.13 (`thintransfer`) for every number field containing the data

In `lemma_9_13` the field `E` contains a finite set of constants that comes from the estimates. Here `E` is any number field
containing `α`, the coefficients of the symbols and the values of the characters of the seeds that occur in them.

* `tail_coeff`, `action_coeff`: the coefficients of the tails and of the functions lie in `E`.
* `prefix_mem`: the values of the prefixes at `α` lie in `E` (`Trace.TransferField.value_mem`).
* `series_field`: the truncated series over `E`. The estimates are made in a larger number field; the numbers lie in `E`, so the
  same bounds hold there (`Trace.TransferField.descend`).
* `lemma_9_13_field`: the lemma. The rotations occur in the rank argument over `K` only, so `E` need not contain their roots of
  unity `ζ_i`. It must contain the values `χ(n)` of the characters, which are zero or roots of unity.
Such fields `E` exist, also above a given number field: `CandidateI.Sections.DataField`.
No external input is used.
-/

set_option autoImplicit false

namespace CandidateI.Sections
noncomputable section

section Field
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField Filter
open CandidateI.Thin CandidateI.Thin.Final CandidateI.Thin.Comp CandidateI.Thin.Arith
open scoped Classical PowerSeries

theorem descend_house {E M : IntermediateField ℚ K} [NumberField E] [NumberField M] {x : M} {y : E}
    (e : (y : K) = x) (int : IsIntegral ℤ x) {A : ℝ} (h : house x ≤ A) : IsIntegral ℤ y ∧ house y ≤ A := by
  obtain ⟨z, hz, iz, bz⟩ := CandidateI.Trace.TransferField.descend E (c := (y : K)) y.2
    ⟨x, e.symm, int, fun σ => (norm_embedding_le_house x σ.toRingHom).trans h⟩
  have zy : z = y := Subtype.ext hz
  rw [zy] at iz bz
  exact ⟨iz, house_le_conj bz⟩

theorem coe_scale {E M : IntermediateField ℚ K} (q : ℕ) {x : M} {y : E} (e : (y : K) = x) :
    (((q : E) * y : E) : K) = (((q : M) * x : M) : K) := by
  change algebraMap E K ((q : E) * y) = algebraMap M K ((q : M) * x)
  rw [map_mul, map_mul, map_natCast, map_natCast]
  exact congrArg _ e

variable {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ} {B : Fin a ⊕ Fin r → L → RowRing S}
  (E : IntermediateField ℚ K) (hB : ∀ i l b, MvPowerSeries.coeff b (B i l) ∈ E)
  (hχ : ∀ (l : L) (χ : ArticleI.Label), l.val = some χ → (∃ i, B i l ≠ 0) →
    ∀ n : ℕ, χ.χ (n : ZMod χ.level) ∈ E)

include hB hχ

theorem term_coeff (j : Fin a ⊕ Fin r) (s n : ℕ) : PowerSeries.coeff n (symTerm (B j) s) ∈ E := by
  rw [coeff_symTerm]
  refine E.sum_mem fun l _ => ?_
  by_cases z : B j l = 0
  · have e : symCoeff (B j l) s = 0 := by
      unfold symCoeff
      split_ifs
      · rw [z]
        exact map_zero _
      · rfl
    rw [e, zero_mul]
    exact E.zero_mem
  · refine E.mul_mem ?_ ?_
    · unfold symCoeff
      split_ifs
      exacts [hB j l _, E.zero_mem]
    · split_ifs
      exacts [CandidateI.Trace.TransferField.seed_coeff E l.val (fun χ h => hχ l χ h ⟨j, z⟩) _, E.zero_mem]

theorem tail_coeff (H : ℝ) (j : Fin a ⊕ Fin r) (n : ℕ) : PowerSeries.coeff n (tail hs B H j) ∈ E := by
  rw [tail, tailB, PowerSeries.coeff_mk]
  exact E.sum_mem fun s _ => term_coeff E hB hχ j s n

theorem action_coeff (reg : ∀ j l, RegularOperator S (B j l)) (j : Fin a ⊕ Fin r) (n : ℕ) :
    PowerSeries.coeff n (action hs (B j)) ∈ E := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (Comp.action_solution hs (reg j)).2.1]
    exact E.zero_mem
  · rw [(symExp hs (B j)).coeff_eq n hn]
    exact E.sum_mem fun s _ => term_coeff E hB hχ j s n

/-- The value of the prefix at `α` lies in `E`. -/
theorem prefix_mem (reg : ∀ j l, RegularOperator S (B j l)) {α : K} (hα : α ∈ E) {F : Type} [NormedField F]
    [CompleteSpace F] (φ : K →+* F) (lt : ‖φ α‖ < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ j, ∃ x ∈ E, valXi hs B φ α j - φ x = ∑' n, placeTerm φ (φ α) (tail hs B H j) n := by
  obtain ⟨s, C, -, fr⟩ := prefix_fraction hs reg φ lt
  filter_upwards [tendsto_natCast_atTop_atTop.eventually fr] with H ⟨m, _, ⟨c⟩⟩
  intro j
  have mem (n : ℕ) : PowerSeries.coeff n (action hs (B j) - tail hs B H j) ∈ E := by
    rw [map_sub]
    exact E.sub_mem (action_coeff hs E hB hχ reg j n) (tail_coeff hs E hB hχ H j n)
  refine ⟨(c.N j).eval α / c.D.eval α,
    CandidateI.Trace.TransferField.value_mem E hα mem (c.equation j) c.regular, ?_⟩
  obtain ⟨u, k, gr⟩ := dilation_growth hs reg
  have gt : LogGrowth (tail hs B H j) := ⟨u, k, fun t n h => by
    rw [tail, tailB, PowerSeries.coeff_mk]
    exact gr j _ t n h⟩
  have gf : LogGrowth (action hs (B j)) := growthSolution (Comp.action_solution hs (reg j))
  exact prefix_value φ (convergePlace φ lt gf) (convergePlace φ lt gt) c.zero c.regular (c.equation j)

/-- `series_every` for every number field `E` containing `α`, the coefficients of the symbols and the values of the
characters of the seeds that occur. -/
theorem series_field (reg : ∀ j l, RegularOperator S (B j l)) (α : K) [NumberField E] :
      ∀ (αE : E) (aα : ℕ), (αE : K) = α → 0 < aα → IsIntegral ℤ ((aα : E) * αE) →
      ∀ (F : Type) [NormedField F] [CompleteSpace F] (φ : K →+* F), LocalNorm φ → ‖φ α‖ < 1 →
      ∀ d u : ℕ, 0 < d → u ≤ d → ∀ J ρ : ℝ, 1 ≤ J → 0 < ρ →
        ∃ (KT K₃ : ℝ) (e : ℕ), 0 ≤ KT ∧ 0 ≤ K₃ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
          ∃ (yE : Fin a → E⟦X⟧) (fE : Fin r → E⟦X⟧) (τy : Fin a → E) (τf : Fin r → E) (QT : ℕ)
            (hT Bv : ℝ), SeriesAt hs B φ α E αE J KT e H yE fE τy τf QT hT Bv ∧
              CountAt hs B φ α E αE d u (calpha aα αE + 1) ρ ε K₃ H τy τf := by
  intro αE aα eα haα hint
  obtain ⟨s₁, tails⟩ := tail_data hs reg
  obtain ⟨s₂, vals⟩ := prefix_data hs reg α
  obtain ⟨M, _, -, sub⟩ := field_exists E (s₁ ∪ s₂)
  have sub₁ : (s₁ : Set K) ⊆ M := fun x hx => sub (mem_coe.mpr (mem_union_left _ hx))
  have sub₂ : (s₂ : Set K) ⊆ M := fun x hx => sub (mem_coe.mpr (mem_union_right _ hx))
  have hα : α ∈ E := eα ▸ αE.2
  have cnt := count_every hs B α E αE aα haα hint
  obtain ⟨KT, e, hKT, td⟩ := tails M sub₁
  intro F _ _ φ ln lt d u hd hu J ρ hJ hρ
  obtain ⟨K₃, hK₃, cnt'⟩ := cnt F φ ln lt d u hd hu ρ hρ
  refine ⟨KT, K₃, e, hKT, hK₃, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, cnt''⟩ := cnt' ε hε
  filter_upwards [td J hJ, vals M sub₂ F φ lt δ hδ, cnt'', prefix_mem hs E hB hχ reg hα φ lt, eventually_ge_atTop 1]
    with H ⟨y', QT, hT, ym', QT1, QTl, hT1, hTl, yd', yp'⟩ ⟨τ', Qt, hQt, Qtl, ht', tv'⟩ hcnt pm H1
  obtain ⟨y, ym⟩ : ∃ y : Fin a ⊕ Fin r → E⟦X⟧, ∀ j, PowerSeries.map (algebraMap E K) (y j) = tail hs B H j :=
    ⟨fun j => PowerSeries.mk fun n => ⟨_, tail_coeff hs E hB hχ H j n⟩, fun j => PowerSeries.ext fun n => by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      rfl⟩
  have yc (j : Fin a ⊕ Fin r) (n : ℕ) : ((PowerSeries.coeff n (y j) : E) : K) = (PowerSeries.coeff n (y' j) : M) := by
    have h := congrArg (PowerSeries.coeff n) ((ym j).trans (ym' j).symm)
    rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at h
  have yd : ∀ j, DenB QT 1 hT 0 (⌊2 * J * H⌋₊ + 1) (y j) := by
    intro j n hn
    obtain ⟨i, h⟩ := yd' j n hn
    rw [pow_one] at i h ⊢
    exact descend_house (coe_scale QT (yc j n)) i h
  have yp : ∀ j, PolyB (resE φ E) 1 e (y j) := by
    intro j n
    have q : resE φ E (PowerSeries.coeff n (y j)) = resE φ M (PowerSeries.coeff n (y' j)) := congrArg φ (yc j n)
    rw [q]
    exact yp' F φ ln j n
  choose x hx vx using pm
  have tx (j : Fin a ⊕ Fin r) : x j = τ' j := φ.injective (sub_right_inj.1 ((vx j).trans (tv' j).symm))
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin a ⊕ Fin r → E, ∀ j, (τ j : K) = τ' j := ⟨fun j => ⟨x j, hx j⟩, tx⟩
  have ht (j : Fin a ⊕ Fin r) : IsIntegral ℤ ((Qt : E) * τ j) ∧ house ((Qt : E) * τ j) ≤ Real.exp (δ * H) :=
    descend_house (coe_scale Qt (hτ j)) (ht' j).1 (ht' j).2
  have tv (j : Fin a ⊕ Fin r) : valXi hs B φ α j - resE φ E (τ j) = ∑' n, placeTerm φ (φ α) (tail hs B H j) n := by
    rw [← tv' j]
    exact congrArg (fun z => valXi hs B φ α j - φ z) (hτ j)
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
      Real.one_le_exp (mul_nonneg hKT lH), fun σ => yd _, fun ρ => yd _, fun σ => yp _,
      fun ρ => yp _, fun σ => ev _, fun ρ => ev _⟩,
    hcnt _ _ Qt hQt Qtl (fun σ => ht _) (fun ρ => ht _)⟩

end Field

section Lemma
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators MvPolynomial Finset NumberField
open Filter CandidateI.Thin CandidateI.Thin.Fam CandidateI.Thin.Final CandidateI.Trace.PrintedFamilies

/-- **Lemma 9.13** (Specialization from packets; label `thintransfer`), for every choice of the table "Order of choices" and
every number field `E` that contains `α` and the data of the list: the coefficients of the symbols (first hypothesis on `E`)
and the values of the characters of the seeds that occur in them (second hypothesis). No other condition is imposed on `E`.
The rest is as in `lemma_9_13`: every `RankList.Choice` of the rotations, of `q = p^{e₀}` and of `c`; every integer `a_α ≥ 1`
with `a_α α` integral; `C = c_α + 1`; every choice of the families of Lemma 9.6; `H` real.
Uses: none.
Difference: `E` need not contain the field `E_0` of Theorem 9.2, which the table adds; for the seed `z` and for trivial characters the second
hypothesis holds for every `E`. The parameter `J` of the table occurs in the proof only. -/
theorem lemma_9_13_field {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ} (pos : 0 < a + r)
    (B : Fin a ⊕ Fin r → L → RowRing S) {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B) {g : ℕ}
    (xt : Fin g → S → ℝ)
    (htr : limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt) {α : K} (nz : α ≠ 0)
    {gs : Fin (r + 1) → Rot p} {e₀ : ℕ} {c : ℝ} (rot : CandidateI.Trace.RankList.Choice hs B gs e₀ c) :
    let q : ℕ := p ^ e₀
    ∀ (E : IntermediateField ℚ K) [NumberField E], (∀ i l b, MvPowerSeries.coeff b (B i l) ∈ E) →
      (∀ (l : L) (χ : ArticleI.Label), l.val = some χ → (∃ i, B i l ≠ 0) → ∀ n : ℕ, χ.χ (n : ZMod χ.level) ∈ E) →
    ∀ (αE : E) (aα : ℕ), (αE : K) = α → 0 < aα → IsIntegral ℤ ((aα : E) * αE) →
      let C : ℝ := Arith.calpha aα αE + 1
    ∀ (F : Type) [NormedField F] [CompleteSpace F] (φ : K →+* F), LocalNorm φ → ‖φ α‖ < 1 →
      let e : ℕ := Module.finrank ℚ E
      let lam : ℝ := -Real.log ‖φ α‖
      let Cα : ℝ := (e + 1) * Arith.calpha aα αE / 50
      let ξ : Fin a ⊕ Fin r → F := values51 φ α fun j => action hs (B j)
    ∀ ρ η : ℝ, 0 < ρ → 0 < η → η < 1 / 10 → (e + 1) * ρ + Cα * η < lam / 2 →
      let c₁ : ℝ := rankC q η a r
    ∀ u d : ℕ, max u (a + r) ≤ d →
      4 * e * (C + 2) * (u * (3 * d : ℝ) ^ (a + r - 1)) ≤ ρ * c₁ * rankX d a r →
      let Kd : ℝ := 8 * e * ((a + r + 2 * d).choose (a + r) : ℝ) / (ρ * c₁ * rankX d a r)
    ∀ N : ℕ, (400 * (4 * (((r + 2) * d : ℕ) : ℝ) + 1) * q / η) ^ 2 ≤ N →
    ∀ τ ν κ : ℕ → ℝ, PrintedChoice S (listSupport B) ⟨p, hp⟩ xt c N τ ν κ → ∀ σ : ℝ, 0 < σ →
    ∃ H₀ C₂ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      (∀ j < N, NoShortRelations σ H (fun i =>
        Dfun S (bprime S ⟨p, hp⟩ xt (ν j) (τ j) (κ j) i) (Real.log H))) →
      ∀ R₀ : MvPolynomial (Fin a ⊕ Fin r) (𝓞 E), 0 < R₀.totalDegree → R₀.totalDegree ≤ u →
        Kd * ell R₀ ≤ H → Real.exp (-(C₂ * H)) ≤ ‖evalInt φ ξ R₀‖ := by
  classical
  intro q
  have hq : 0 < q := pow_pos (hs p hp).pos e₀
  have hc0 := rot.c_pos
  have hc := rot.c_le
  have rk := rank_every hs hp ad nz xt htr rot
  intro E _ hB hχ αE aα eα haα hint
  have sr := series_field hs E hB hχ ad.regular α αE aα eα haα hint
  intro C F _ _ φ ln lt e lam Cα ξ ρ η hρ hη hη1 choice c₁ u d hd1 hdeg Kd N hN τ ν κ hF' σ hσ
  have hC : 0 ≤ C := by
    have := Arith.calpha_nonneg αE haα
    change 0 ≤ Arith.calpha aα αE + 1
    linarith
  have sm := listSupport_smooth hs B
  have hF := famChoice_of_printed S hs sm ⟨p, hp⟩ xt htr hF'
  have αn : 0 < ‖φ α‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr nz)
  have hlamα : ‖φ α‖ = Real.exp (-lam) := by
    change ‖φ α‖ = Real.exp (-(-Real.log ‖φ α‖))
    rw [neg_neg, Real.exp_log αn]
  have he : (1 : ℝ) ≤ Module.finrank ℚ E := Nat.one_le_cast.mpr Module.finrank_pos
  have hc₁ : 0 < c₁ := rankC_pos hq hη a r
  have hud : u ≤ d := (le_max_left _ _).trans hd1
  have htd : a + r ≤ d := (le_max_right _ _).trans hd1
  have hd0 : 0 < d := pos.trans_le htd
  have hXd : 0 < rankX d a r := Real.rpow_pos_of_pos (by exact_mod_cast hd0) _
  have hpos : 0 < ρ * c₁ * rankX d a r := by positivity
  have hch : (0 : ℝ) < ((a + r + 2 * d).choose (a + r) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hN0 : 0 < N := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < (400 * (4 * (((r + 2) * d : ℕ) : ℝ) + 1) * q / η) ^ 2 := by positivity
    exact_mod_cast this.trans_le hN
  obtain ⟨J₀, rkJ⟩ := rk d hd0
  obtain ⟨J, hJ₀, hJ⟩ : ∃ J : ℝ, J₀ < J ∧ 1 ≤ J :=
    ⟨max J₀ 0 + 1, by linarith [le_max_left J₀ 0], by linarith [le_max_right J₀ 0]⟩
  have hσ2 : 0 < σ / 2 := half_pos hσ
  have rkH := tendsto_natCast_atTop_atTop.eventually
    (rkJ J hJ₀ N hN0 τ ν κ hF (σ / 2) η hσ2 hη hη1 hN)
  obtain ⟨KT, K₃, e', hKT, hK₃, srH⟩ := sr F φ ln lt d u hd0 hud J ρ hJ hρ
  obtain ⟨ε, hε, hεle⟩ : ∃ ε : ℝ, 0 < ε ∧
      8 * Module.finrank ℚ E * ((a + r + 2 * d).choose (a + r) : ℝ) * ε ≤ ρ * c₁ * rankX d a r := by
    refine ⟨ρ * c₁ * rankX d a r / (8 * Module.finrank ℚ E *
      ((a + r + 2 * d).choose (a + r) : ℝ)), by positivity, le_of_eq ?_⟩
    field_simp
  obtain ⟨H₀, C₂, main⟩ := transfer_at_scale hs B pos φ ln eα haα hint (q := q) (u := u)
    (e' := e') (C := C) (J := J) (KT := KT) (K₃ := K₃) hρ hη hη1 choice hlamα hC hJ hKT hK₃
    rfl rfl htd hpos hdeg rfl hεle
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp (rkH.and (srH ε hε))
  obtain ⟨H₂, hH₂⟩ := eventually_atTop.mp (nr_ceil hσ)
  refine ⟨max 1 (max H₀ (max H₁ H₂)), 2 * max C₂ 0, fun H hH hNR R₀ hdeg0 hdegu hKH => ?_⟩
  have g1 : 1 ≤ H := (le_max_left _ _).trans hH
  have g2 : H₀ ≤ H := ((le_max_left _ _).trans (le_max_right _ _)).trans hH
  have g3 : (H₁ : ℝ) ≤ H :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hH
  have g4 : H₂ ≤ H :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hH
  have cl : H ≤ (⌈H⌉₊ : ℝ) := Nat.le_ceil H
  have cl2 : (⌈H⌉₊ : ℝ) ≤ 2 * H := by linarith [Nat.ceil_lt_add_one (show 0 ≤ H by linarith)]
  obtain ⟨rkA, srA⟩ := hH₁ ⌈H⌉₊ (by exact_mod_cast g3.trans cl)
  have hxt : ∀ l, xt l ∈ Fam.simplex S := fun l =>
    limSupport_sub S hs sm (xt_mem S ⟨p, hp⟩ xt htr l).1
  have nr' : ∀ j : Fin N, NRAt (σ / 2) (⌈H⌉₊ : ℝ) (fun i =>
      Dfun S (bprime S ⟨p, hp⟩ xt (ν j) (τ j) (κ j) i) (Real.log (⌈H⌉₊ : ℝ))) := by
    intro j
    have hτ0 := hF.tau_pos S ⟨p, hp⟩ xt j j.isLt.le
    have hτ1 := hF.tau_le_c S ⟨p, hp⟩ xt j.isLt.le
    have hκ1 := hF.kappa_le_one S ⟨p, hp⟩ xt hc j.isLt
    have hν1 : ν j ≤ 1 := by
      have h1 := hF.ν_le j j.isLt
      have h2 : τ j / (4 * ((g : ℝ) + 1)) ≤ τ j :=
        div_le_self hτ0.le (by linarith [Nat.cast_nonneg (α := ℝ) g])
      linarith
    refine hH₂ H g4 _ _ (fun i => ?_) ((noShortRelations_iff _ _ _).1 (hNR j j.isLt))
    exact Dfun_nest S hs (bprime_nonneg S ⟨p, hp⟩ xt hxt hν1 hτ0.le (by linarith) i)
      (Real.log_le_log (by linarith) cl)
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (main ⌈H⌉₊ (g2.trans cl) (rkA nr') srA R₀ hdeg0 hdegu (hKH.trans cl))
  calc C₂ * (⌈H⌉₊ : ℝ) ≤ max C₂ 0 * (⌈H⌉₊ : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    _ ≤ max C₂ 0 * (2 * H) := mul_le_mul_of_nonneg_left cl2 (le_max_right _ _)
    _ = 2 * max C₂ 0 * H := by ring

end Lemma

end
end CandidateI.Sections
