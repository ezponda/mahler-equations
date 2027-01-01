import CandidateI.Sections.ShortRelations
import CandidateI.Sections.TransferChoices

/-!
# Article I, Lemma 9.13 (`thintransfer`): specialization from packets, with the choices of the table

`lemma_9_13` states the lemma for every choice allowed by the table "Order of choices" of Section 9 and for real `H`;
`lemma_9_13_choices` says that such choices exist.
No external input is used: (thinNR) is a hypothesis on `H`, as in print.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators MvPolynomial Finset NumberField
open Filter CandidateI.Thin CandidateI.Thin.Fam CandidateI.Thin.Final CandidateI.Trace.PrintedFamilies

namespace CandidateI.Sections
noncomputable section

/-! ### Real scales -/

/-- (thinNR) at a large real `H` with `σ` gives (thinNR) at `⌈H⌉` with `σ/2`, for nested divisors. -/
theorem nr_ceil {σ : ℝ} (hσ : 0 < σ) : ∀ᶠ H : ℝ in atTop, ∀ {m : ℕ} (D D' : Fin m → ℕ),
    (∀ i, D i ∣ D' i) → NRAt σ H D → NRAt (σ / 2) (⌈H⌉₊ : ℝ) D' := by
  have e : 0 < 3 * σ / 2 := by positivity
  filter_upwards [(tendsto_rpow_atTop e).eventually_ge_atTop ((2 : ℝ) ^ (1 + 3 * σ / 2)),
    eventually_ge_atTop 1] with H h1 h2 m D D' dv nr x hd hb ne
  have h0 : 0 < H := by linarith
  have n1 : (1 : ℝ) ≤ (⌈H⌉₊ : ℝ) := h2.trans (Nat.le_ceil H)
  have n2 : (⌈H⌉₊ : ℝ) ≤ 2 * H := by linarith [(Nat.ceil_lt_add_one h0.le)]
  have big : (⌈H⌉₊ : ℝ) ^ (1 + 3 * σ / 2) ≤ H ^ (1 + 3 * σ) := by
    calc (⌈H⌉₊ : ℝ) ^ (1 + 3 * σ / 2) ≤ (2 * H) ^ (1 + 3 * σ / 2) :=
          Real.rpow_le_rpow (by linarith) n2 (by linarith)
      _ = 2 ^ (1 + 3 * σ / 2) * H ^ (1 + 3 * σ / 2) := Real.mul_rpow (by norm_num) h0.le
      _ ≤ H ^ (3 * σ / 2) * H ^ (1 + 3 * σ / 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg h0.le _)
      _ = H ^ (1 + 3 * σ) := by
          rw [← Real.rpow_add h0]
          congr 1
          ring
  have small : (⌈H⌉₊ : ℝ) ^ (3 * σ / 2) ≤ H ^ (3 * σ) := by
    calc (⌈H⌉₊ : ℝ) ^ (3 * σ / 2) ≤ (2 * H) ^ (3 * σ / 2) :=
          Real.rpow_le_rpow (by linarith) n2 (by linarith)
      _ = 2 ^ (3 * σ / 2) * H ^ (3 * σ / 2) := Real.mul_rpow (by norm_num) h0.le
      _ ≤ H ^ (3 * σ / 2) * H ^ (3 * σ / 2) :=
          mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith)).trans h1) (Real.rpow_nonneg h0.le _)
      _ = H ^ (3 * σ) := by
          rw [← Real.rpow_add h0]
          congr 1
          ring
  have e1 : 1 + 3 * (σ / 2) = 1 + 3 * σ / 2 := by ring
  have e2 : 3 * (σ / 2) = 3 * σ / 2 := by ring
  rw [e2]
  rw [e1] at hb
  exact small.trans_lt (nr x (fun i => (Int.natCast_dvd_natCast.2 (dv i)).trans (hd i))
    (fun i => (hb i).trans big) ne)

/-! ### The transfer at one scale, for every `η < 1/10` -/

section Scale
variable {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ} (B : Fin a ⊕ Fin r → L → RowRing S)

/-- `CandidateI.Thin.Final.scale_transfer` with the printed range `η < 1/10`. -/
theorem transfer_at_scale (pos : 0 < a + r) {F : Type} [NormedField F] [CompleteSpace F]
    (φ : K →+* F) (ln : LocalNorm φ) {α : K} {E : IntermediateField ℚ K} [NumberField E] {αE : E}
    (eα : (αE : K) = α) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * αE))
    {u d q e' : ℕ} {ρ η lam C J KT K₃ ε Kd c₁ Xd : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hη1 : η < 1 / 10)
    (choice : (Module.finrank ℚ E + 1) * ρ + (Module.finrank ℚ E + 1) * Arith.calpha aα αE / 50 * η <
      lam / 2) (hlamα : ‖φ α‖ = Real.exp (-lam)) (hC : 0 ≤ C) (hJ : 1 ≤ J) (hKT : 0 ≤ KT)
    (hK₃ : 0 ≤ K₃) (ec₁ : c₁ = rankC q η a r) (eXd : Xd = rankX d a r) (htd : a + r ≤ d)
    (hpos : 0 < ρ * c₁ * Xd)
    (hdeg : 4 * Module.finrank ℚ E * (C + 2) * ((u : ℝ) * (3 * d : ℝ) ^ (a + r - 1)) ≤
      ρ * c₁ * Xd)
    (eKd : Kd = 8 * Module.finrank ℚ E * ((a + r + 2 * d).choose (a + r) : ℝ) / (ρ * c₁ * Xd))
    (hεle : 8 * Module.finrank ℚ E * ((a + r + 2 * d).choose (a + r) : ℝ) * ε ≤ ρ * c₁ * Xd) :
    ∃ H₀ C₂ : ℝ, ∀ H : ℕ, H₀ ≤ H → RankAt hs B α q d J η H →
      (∃ (yE : Fin a → PowerSeries E) (fE : Fin r → PowerSeries E) (τy : Fin a → E) (τf : Fin r → E)
        (QT : ℕ) (hT Bv : ℝ), SeriesAt hs B φ α E αE J KT e' H yE fE τy τf QT hT Bv ∧
          CountAt hs B φ α E αE d u C ρ ε K₃ H τy τf) →
      ∀ R₀ : MvPolynomial (Fin a ⊕ Fin r) (𝓞 E), 0 < R₀.totalDegree → R₀.totalDegree ≤ u →
        Kd * ell R₀ ≤ H →
        Real.exp (-(C₂ * H)) ≤ ‖evalInt φ (values51 φ α fun j => action hs (B j)) R₀‖ := by
  classical
  have hlamα' : ‖resE φ E αE‖ = Real.exp (-lam) := by
    rw [← hlamα, ← eα]
    rfl
  obtain ⟨H₀, C₂, -, -, main⟩ := Arith.thintransfer_rank (resE φ E) (ln.liou E) αE haα hint
    (s := a) (r := r) (d := d) (c := e') (J := J) (KS := 2) (KT := KT) (KR := 2) (K₃ := K₃)
    hρ.le hη.le (by linarith) rfl choice hlamα' hC (by linarith) (by norm_num) hKT (by norm_num)
    hK₃
  have est := tendsto_natCast_atTop_atTop.eventually (scale_estimates
    ((Fintype.card (Sym (Option (Fin a)) d) * Fintype.card (Fin (r + 1) × Comp.Expo r d) : ℕ) : ℝ)
    (Nat.cast_nonneg _) hJ (show η ≤ 1 by linarith))
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp est
  refine ⟨max H₀ H₁, C₂, ?_⟩
  rintro H hH ⟨Ef, Cl, hEf, hCl, hpw, hrank⟩ ⟨yE, fE, τy, τf, QT, hT, Bv, sd, Q, hQ, hQlog, box⟩
    R₀ hdeg0 hdegu hKH
  obtain ⟨est1, est2, est3, est4, est5⟩ := hH₁ H (by exact_mod_cast (le_max_right _ _).trans hH)
  obtain ⟨m, b, Vbox, Yb, inj, hYb, hYb2, hm, lb, first⟩ := box R₀ hdeg0 hdegu
  have hJH : 0 ≤ 2 * J * (H : ℝ) := by positivity
  have hr := rank_over hs B (d := d) (Ef := Ef) sd.y_tail sd.f_tail
    (Comp.pk (Comp.pfSet Ef (Fam.wit S (listSupport B) J H) ((r + 2) * d) (⌊2 * J * H⌋₊ + 1))
      (scaleG H) (J * H)) αE
  rw [eα] at hr
  have hrankE := hrank.trans (Nat.cast_le.mpr hr)
  rw [← ec₁, ← eXd] at hrankE
  have hcard := (rank_card (d := d) (yE := yE) (fE := fE) hEf
    (Comp.pk (Comp.pfSet Ef (Fam.wit S (listSupport B) J H) ((r + 2) * d) (⌊2 * J * H⌋₊ + 1))
        (scaleG H) (J * H)) αE).trans est1
  have ne : MvPolynomial.map (algebraMap (𝓞 E) E) R₀ ≠ 0 := by
    intro z
    have : R₀ = 0 := MvPolynomial.map_injective _ RingOfIntegers.coe_injective
      (z.trans (map_zero _).symm)
    rw [this, MvPolynomial.totalDegree_zero] at hdeg0
    exact lt_irrefl 0 hdeg0
  have fin := main H (Real.log H) (scaleG (H : ℝ)) ((le_max_left _ _).trans hH) rfl est4 est5
    (scaleG (H : ℝ)) rfl Ef (Fam.wit S (listSupport B) J H) Cl r q (⌊2 * J * (H : ℝ)⌋₊ + 1)
    (J * H) hCl hpw le_rfl est3 est2
    yE fE QT hT Bv sd.QT_pos sd.QT_log sd.hT_one sd.hT_le sd.Bv_one sd.Bv_le sd.y_den sd.f_den
    sd.y_poly sd.f_poly
    (fun σ' => supp_of_map E (sd.y_tail σ') (tail_supp hs B hJH _))
    (fun ρ' => supp_of_map E (sd.f_tail ρ') (tail_supp hs B hJH _))
    τy τf (valXi hs B φ α) sd.y_val sd.f_val hcard Q hQ hQlog
    (MvPolynomial.map (algebraMap (𝓞 E) E) R₀) ne m b Vbox Yb inj hYb hYb2
    (a + r) u R₀.totalDegree c₁ Xd (ell R₀) ε Kd pos htd hdegu hm lb hpos hrankE hdeg eKd hKH
    hεle
  have fin' := fin fun N' sel li => by
    have inj' : Function.Injective (fun i => ((sel i).1, (sel i).2.2)) := by
      intro i i' h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      refine li.injective ?_
      simp only at h1 h2
      simp only [h1, h2]
    have h := first Ef hEf N' sel inj'
    refine le_trans (le_of_eq ?_) h
    refine congrArg (fun k : ℕ => Real.log (k : ℝ)) (congrArg Finset.card ?_)
    ext w
    simp only [mem_image]
  have ev : evalInt φ (values51 φ α fun j => action hs (B j)) R₀ =
      MvPolynomial.eval₂Hom (resE φ E) (valXi hs B φ α)
        (MvPolynomial.map (algebraMap (𝓞 E) E) R₀) := by
    rw [MvPolynomial.eval₂Hom_map_hom]
    rfl
  rw [ev]
  exact fin'.1

end Scale

/-- **Lemma 9.13** (Specialization from packets; label `thintransfer`), for every choice of the table
"Order of choices".

List: an adapted list `B = (𝐲, 𝐟)` of `t = a + r ≥ 1` symbols with finite trace `{x^{(1)}, …, x^{(g)}}` at `p`
(`Adapted`), `r` the number of functions `𝐟`, `k = r + 1`; every choice of the rotations `ζ_1, …, ζ_k`, of `q = p^{e₀}`
and of `c` (`RankList.Choice`: `ζ_1 = 1`, `ζ_i^q = 1`, `q ≥ p`, the functions (13) have independent classes,
`c = min(1/2, c_y/2)`).
Point: `E` is any number field that contains `s` and `α`, where `s` is a finite set of algebraic numbers depending on the list
and on `α` only; `a_α ≥ 1` is any integer with `a_α α` integral; `C = c_α + 1`. `φ` is an embedding in a complete field with
a norm of the kind `LocalNorm`; every complex embedding and every normalized finite place is one (`localNorm_complex`,
`localNorm_finite`). `e = [E : ℚ]`, `λ = -log|α|_v`, `C_α = (e+1)c_α/50`; `ρ, η > 0`, `(e+1)ρ + C_α η < λ/2`,
`η < 1/10`; `c_1 = rankC q η a r`.
Degree: `d ≥ max(u, t)` with `ρ c_1 d^{t - r/k} ≥ 4e(C+2)u(3d)^{t-1}`; `K_d = 8e binom(t+2d, t)/(ρ c_1 d^{t - r/k})`;
`L = (k+1)d`; `N ≥ (400(4L+1)q/η)²`.
Families: every choice of Lemma 9.6, and `σ > 0`.

Then there are `H_0` and `C_2` such that for every real `H ≥ H_0` at which every family satisfies (thinNR), and every
nonconstant `R_0 ∈ 𝓞_E[𝐘]` of degree at most `u` with `H ≥ K_d ℓ(R_0)`, `|R_0(ξ)|_v ≥ exp(-C_2 H)`.
Uses: none.
Difference: "the data" that `E` contains in print is the finite set `s`, which is not described further; the parameter `J` of
the table occurs in the proof only. -/
theorem lemma_9_13 {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ} (pos : 0 < a + r)
    (B : Fin a ⊕ Fin r → L → RowRing S) {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B) {g : ℕ}
    (xt : Fin g → S → ℝ)
    (htr : limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt) {α : K} (nz : α ≠ 0)
    {gs : Fin (r + 1) → Rot p} {e₀ : ℕ} {c : ℝ} (rot : CandidateI.Trace.RankList.Choice hs B gs e₀ c) :
    let q : ℕ := p ^ e₀
    ∃ s : Finset K, ∀ (E : IntermediateField ℚ K) [NumberField E], (s : Set K) ⊆ E →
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
  obtain ⟨s, sr'⟩ := series_every hs ad.regular α
  refine ⟨s, fun E _ sub αE aα eα haα hint => ?_⟩
  have sr := sr' E sub αE aα eα haα hint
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

/-- The choices of `lemma_9_13` can be made: rotations, `q = p^{e₀}` and `c` exist for every adapted list, and every number
field `E₀` is contained in a number field `E` that contains `s`, `α`. Uses: none. -/
theorem lemma_9_13_choices {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    (B : Fin a ⊕ Fin r → L → RowRing S) {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B) :
    (∃ (gs : Fin (r + 1) → Rot p) (e₀ : ℕ) (c : ℝ), CandidateI.Trace.RankList.Choice hs B gs e₀ c) ∧
    ∀ (s : Finset K) (α : K) (E₀ : IntermediateField ℚ K) [NumberField E₀],
      ∃ (E : IntermediateField ℚ K) (_ : NumberField E) (αE : E) (aα : ℕ), E₀ ≤ E ∧ (s : Set K) ⊆ E ∧
        (αE : K) = α ∧ 0 < aα ∧ IsIntegral ℤ ((aα : E) * αE) := by
  classical
  refine ⟨CandidateI.Trace.RankList.choice_exists hs hp ad, fun s α E₀ _ => ?_⟩
  obtain ⟨E, nf, le, sub⟩ := field_exists E₀ (insert α s)
  have hα : α ∈ E := sub (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  obtain ⟨aα, haα, hint⟩ := integerScale (⟨α, hα⟩ : E)
  exact ⟨E, nf, ⟨α, hα⟩, aα, le, fun x hx => sub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)), rfl, haα, hint⟩

end
end CandidateI.Sections
