import Core.Return179

/-!
# Degree bounds for the Witt map of the article (Article II, Lemma 3.3, `norm:size`)

Printed statement: let `N_max`, `M_max` be the largest of the block lengths and of the site labels. The map
(`norm:map`) has `t = Σ_{(c,g)} d_f (J+1) Σ_{m ∈ M} N_m` variables. The coordinates of `(x, Φ(Y))` have a common
denominator of constant term one, with total degrees of the denominator and all cleared coordinates at most `Δ ≥ 2`
satisfying `log Δ = O(N_max + log(2 + M_max))`. The constant depends only on the fixed data.

`map_size` proves it for the actual reduced system of a finite list. The fixed data are the set `T` of the blocks with
their nodes and inputs, the bound `J` for the orders and the model `a`; the constant `c` is chosen before the list
`u` and its grid `g`. `M'` and `N'` are bounds for the site labels and lengths, in particular `M_max` and `N_max`. The
rows `r` represent `Φ` (`Represents g a gp r`: the coordinate `k` of `Φ` is `r.p k / r.d k`), all with the same
denominator `Q`.

The stable theorem `II179.lemma33` is the statement for abstract rows whose degrees are bounded (`Row.fits`); here the
bound for the actual rows (`II159.fits`) is supplied.

Difference: none. In this development the polynomials `P, Q` of Lemma 3.1 are common to all the blocks, so
`d_f = deg P · deg Q` is the same for all of them.

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Local
open II105 II106 II107 II108 II150 II151 II153 II154 II155 II156 II157 II119 II159 II179 Finset
open scoped Classical

variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {T : Tags N G} {d : Pair l j T J}

/-- The number of variables: `Σ_{(c,g)} d_f (J+1) Σ_m N_m`. -/
theorem grid_dimension {u : Fin m → Index q G N} (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par) :
    g.columns.dim = ∑ b : activeBlocks u, d.P.natDegree * d.Q.natDegree * (J + 1) * ∑ s : g.Sites b, II153.len s := by
  have E : g.columns.dim = ∑ z : g.Slot, II153.len z.2.1 := by
    change Fintype.card (Σ i, Fin (g.lengths i)) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Equiv.sum_comp g.enum fun z : g.Slot => II153.len z.2.1
  rw [E, Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  have hv : g.par.v b.val + 1 = d.P.natDegree := by rw [gp, a.V]
  have hw : g.par.w b.val + 1 = d.Q.natDegree := by rw [gp, a.W]
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  change ∑ _y : Fin (J + 1) × Fin (g.par.v b.val + 1) × Fin (g.par.w b.val + 1), II153.len s = _
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, hv, hw, smul_eq_mul]
  ring

variable (C : Type) [Field C] [Algebra (ZMod l) C]

/-- **Lemma 3.3** (`norm:size`) for the actual map of a finite list. -/
theorem map_size (t : Data l q I G) (a : Model t d) :
    ∃ c : ℝ, ∀ {m M : ℕ} {u : Fin m → Index q G N} (g : Grid t j u M J) (gp : g.par = a.par),
      activeBlocks u ⊆ projected T → ∀ M' N' : ℕ, (∀ i, g.columns.site i ≤ M' ∧ g.columns.len i ≤ N') →
      g.columns.dim =
        ∑ b : activeBlocks u, d.P.natDegree * d.Q.natDegree * (J + 1) * ∑ s : g.Sites b, II153.len s ∧
      ∃ (Δ : ℕ) (Q : Polynomial C) (r : LocalRows C g.columns.dim), Represents g a gp r ∧
        2 ≤ Δ ∧ Real.log Δ ≤ c * ((N' : ℝ) + Real.log (2 + M')) ∧
        Q.coeff 0 = 1 ∧ Q.natDegree ≤ Δ ∧ (Polynomial.X * Q).natDegree ≤ Δ ∧
        ∀ k, r.d k = Q ∧ (r.p k).totalDegree ≤ Δ := by
  obtain ⟨B, hB⟩ := II159.fits t a
  let D := d.P.natDegree * d.Q.natDegree * (J + 1)
  obtain ⟨c, hc⟩ := II179.cost l B ((projected T).card * D)
  refine ⟨c, ?_⟩
  intro m M u g gp sub M' N' hb
  have dim := grid_dimension g a gp
  refine ⟨dim, ?_⟩
  -- the number of variables
  have hsite (b : activeBlocks u) (s : g.Sites b) : 0 < s.val ∧ s.val ≤ M' ∧ II153.len s ≤ N' := by
    let z : g.Slot := ⟨b, s, 0, 0, 0⟩
    have H := hb (g.enum.symm z)
    have e1 : g.columns.site (g.enum.symm z) = s.val := by
      change (g.enum (g.enum.symm z)).2.1.val = _
      rw [Equiv.apply_symm_apply]
    have e2 : g.columns.len (g.enum.symm z) = II153.len s := by
      change II153.len (g.enum (g.enum.symm z)).2.1 = _
      rw [Equiv.apply_symm_apply]
    rw [e1, e2] at H
    exact ⟨(g.validSite b s).1, H⟩
  have small : g.columns.dim ≤ (projected T).card * D * M' * N' := by
    rw [dim]
    have each (b : activeBlocks u) : D * ∑ s : g.Sites b, II153.len s ≤ D * (M' * N') := by
      refine Nat.mul_le_mul_left _ ((sum_le_sum fun s _ => (hsite b s).2.2).trans ?_)
      rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe]
      refine Nat.mul_le_mul_right _ ?_
      have s1 : sites g.startSet (t.more b.val.1) (Nat.log l M) ⊆ Icc 1 M' := fun s hs =>
        mem_Icc.mpr ⟨(hsite b ⟨s, hs⟩).1, (hsite b ⟨s, hs⟩).2.1⟩
      simpa using card_le_card s1
    refine (sum_le_sum fun b _ => each b).trans ?_
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_coe]
    calc (activeBlocks u).card * (D * (M' * N')) ≤ (projected T).card * (D * (M' * N')) :=
          Nat.mul_le_mul_right _ (card_le_card sub)
      _ = _ := by ring
  -- the rows
  choose q' p' h0 hd hp' rep using fun k => II159.clear C _ (hB g gp sub (g.columns.index k).1)
    _ (g.columns.index k).2.isLt
  have bound (i : Fin g.columns.count) : cap l B (g.columns.site i) (g.columns.len i) ≤ cap l B M' N' := by
    have H := hb i
    have hl := hp.out.pos
    unfold cap
    gcongr
    · exact H.1
    · exact H.2
    · exact H.2
  obtain ⟨_, hQ, hX, hP⟩ := II156.common q' p' (cap l B M' N') (fun k =>
    ⟨(h0 k).trans_ne one_ne_zero, (hd k).trans (bound _), (hp' k).trans (bound _)⟩)
  have q0 : (den q').coeff 0 = 1 := by
    change Polynomial.constantCoeff (∏ i, q' i) = 1
    rw [map_prod]
    exact prod_eq_one fun i _ => h0 i
  refine ⟨delta l B M' N' g.columns.dim, den q', ⟨fun _ => den q', num q' p', fun _ => q0.trans_ne one_ne_zero⟩,
    fun k => ?_, by unfold delta; omega, hc M' N' _ small, q0, hQ, hX, fun k => ⟨rfl, hP k⟩⟩
  have e := rep k
  change Presents C _ _ (den q') (num q' p' k)
  unfold Presents at *
  rw [num, map_mul, II179.factor, e, den_eq q' k, Polynomial.coe_mul, map_mul, mul_assoc]

end CandidateII.Local
