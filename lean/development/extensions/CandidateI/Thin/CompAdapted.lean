import CandidateI.Thin.FinalShape
import CandidateI.Thin.CompList
import ArticleOne.I4DescensoRotationAction
import Exact.IndependentRotations
import Exact.DropPrime

/-!
# Proposition `thinrank` for an adapted list

Article I, `papers/I/thin.tex`, Section `thinplan` (paragraphs "Rotations", "The share of `p` in
`𝐲`", "Tails") and Proposition `thinrank`.

* `tupleInput_adapted`: the input of Theorem `fixedorder` for (`thintuple`), from `Adapted`:
  the entries are solutions over `S` ((F1): `regularRowSolution`, `rotatedSolution`), the
  rotations come from Lemma `rotcopies` (`ArticleI.independentRotations`), and the classes are
  independent (`tuple_indep`, the printed argument "reducing a linear relation modulo `I_p`").
* `pre_gT`: rational prefixes of the list give rational prefixes of (`thintuple`) with one
  common denominator.
* `rankShape_of_adapted`: `RankShape` (the consumer's statement, `FinalShape`) from `Adapted`,
  the finite trace, `PrefixShape` and the share of `p` in `𝐲` (`ShareP`, named hypothesis).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset Filter
open CandidateI.Thin.Final CandidateI.Thin.Fam
open scoped Classical

namespace CandidateI.Thin.Comp
noncomputable section

/-! ### Fixed classes -/

theorem rootVal_pow {p : ℕ} (g : Rot p) : ∃ n : ℕ, rootVal p g ^ (p ^ n) = 1 := by
  obtain ⟨n, h⟩ := g.property
  refine ⟨n, ?_⟩
  show ((g : Kˣ) : K) ^ (p ^ n) = 1
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

theorem fixedMod_of_fixedClasses {p : ℕ} {F : Series} (h : cl F ∈ fixedClasses p) :
    F ∈ fixedMod p := by
  show ∀ g : Rot p, rotate g F - F ∈ rational
  intro g
  obtain ⟨n, hn⟩ := rootVal_pow g
  exact (mem_fixedClasses p F).mp h n (rootVal p g) hn

theorem fixedClasses_of_fixedMod {p : ℕ} (hp : p.Prime) {F : Series} (h : F ∈ fixedMod p) :
    cl F ∈ fixedClasses p := by
  rw [mem_fixedClasses]
  intro n ζ hζ
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero n hp.ne_zero)] at hζ
    exact zero_ne_one hζ
  let u : Kˣ := Units.mk0 ζ hζ0
  have hu : u ∈ rootsGroup p := by
    show ∃ n : ℕ, u ^ (p ^ n) = 1
    exact ⟨n, Units.ext (by simp [u, hζ])⟩
  exact h ⟨u, hu⟩

/-! ### The tuple (`thintuple`) -/

/-- **Independence of the classes of (`thintuple`)**, printed paragraph "Rotations". -/
theorem tuple_indep {p : ℕ} (hp : p.Prime) {s r k' : ℕ} (y : Fin s → Series) (f : Fin r → Series)
    (gs : Fin (k' + 1) → Rot p)
    (hgs : ∀ a : Fin (k' + 1) → Fin r → K,
      (∑ j, rotate (gs j) (∑ i, a j i • f i)) ∈ fixedMod p → ∀ j, (∑ i, a j i • f i) ∈ fixedMod p)
    (hy : ∀ σ, cl (y σ) ∈ fixedClasses p) (hyi : LinearIndependent K (fun σ => cl (y σ)))
    (hfree : LinearIndependent K ((fixedClasses p).mkQ ∘ fun ρ => cl (f ρ))) :
    LinearIndependent K (cl ∘ gT y f (fun i => rootVal p (gs i))) := by
  rw [Fintype.linearIndependent_iff]
  intro w hw
  have hZ : ∑ x, w x • gT y f (fun i => rootVal p (gs i)) x ∈ rational := by
    have h : cl (∑ x, w x • gT y f (fun i => rootVal p (gs i)) x) = 0 := by
      rw [map_sum]; simpa only [map_smul, Function.comp_apply] using hw
    exact (Submodule.Quotient.mk_eq_zero rational).mp h
  have hsplit : ∑ x, w x • gT y f (fun i => rootVal p (gs i)) x =
      (∑ σ, w (Sum.inl σ) • y σ) + ∑ i : Fin k', ∑ ρ, w (Sum.inr (i, ρ)) •
        (rotate (gs i.succ) (f ρ) - rotate (gs ⟨0, Nat.succ_pos k'⟩) (f ρ)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hYc : cl (∑ σ, w (Sum.inl σ) • y σ) ∈ fixedClasses p := by
    rw [map_sum]
    exact Submodule.sum_mem _ fun σ _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hy σ)
  have hYf := fixedMod_of_fixedClasses hYc
  have hWf : (∑ i : Fin k', ∑ ρ, w (Sum.inr (i, ρ)) •
        (rotate (gs i.succ) (f ρ) - rotate (gs ⟨0, Nat.succ_pos k'⟩) (f ρ))) ∈ fixedMod p := by
    have h := (fixedMod p).sub_mem (rationalFixed p hZ) hYf
    rwa [hsplit, add_sub_cancel_left] at h
  let a : Fin (k' + 1) → Fin r → K :=
    Fin.cons (fun ρ => -∑ i, w (Sum.inr (i, ρ))) (fun i ρ => w (Sum.inr (i, ρ)))
  have ha0 : ∑ ρ, a 0 ρ • f ρ = -∑ i : Fin k', ∑ ρ, w (Sum.inr (i, ρ)) • f ρ := by
    simp only [a, Fin.cons_zero, neg_smul, Finset.sum_neg_distrib, Finset.sum_smul]
    rw [Finset.sum_comm]
  have has : ∀ i : Fin k', ∑ ρ, a i.succ ρ • f ρ = ∑ ρ, w (Sum.inr (i, ρ)) • f ρ := fun i => by
    simp only [a, Fin.cons_succ]
  have h0 : (0 : Fin (k' + 1)) = ⟨0, Nat.succ_pos k'⟩ := Fin.ext (by simp)
  have hW' : ∑ j, rotate (gs j) (∑ ρ, a j ρ • f ρ) = ∑ i : Fin k', ∑ ρ, w (Sum.inr (i, ρ)) •
        (rotate (gs i.succ) (f ρ) - rotate (gs ⟨0, Nat.succ_pos k'⟩) (f ρ)) := by
    rw [Fin.sum_univ_succ, ha0, map_neg, map_sum]
    simp only [a, Fin.cons_succ, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    rw [← h0]
    abel
  have hfix := hgs a (by rw [hW']; exact hWf)
  have hc : ∀ i : Fin k', ∀ ρ, w (Sum.inr (i, ρ)) = 0 := by
    intro i
    have h1 : (∑ ρ, w (Sum.inr (i, ρ)) • f ρ) ∈ fixedMod p := by rw [← has i]; exact hfix i.succ
    have h2 := fixedClasses_of_fixedMod hp h1
    have h3 : (fixedClasses p).mkQ (cl (∑ ρ, w (Sum.inr (i, ρ)) • f ρ)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr h2
    simp only [map_sum, map_smul] at h3
    exact Fintype.linearIndependent_iff.mp hfree (fun ρ => w (Sum.inr (i, ρ))) h3
  have hWz : (∑ i : Fin k', ∑ ρ, w (Sum.inr (i, ρ)) •
        (rotate (gs i.succ) (f ρ) - rotate (gs ⟨0, Nat.succ_pos k'⟩) (f ρ))) = 0 := by
    simp only [hc, zero_smul, Finset.sum_const_zero]
  rw [hsplit, hWz, add_zero] at hZ
  have hb : ∀ σ, w (Sum.inl σ) = 0 := by
    have h : cl (∑ σ, w (Sum.inl σ) • y σ) = 0 := (Submodule.Quotient.mk_eq_zero rational).mpr hZ
    simp only [map_sum, map_smul] at h
    exact Fintype.linearIndependent_iff.mp hyi _ h
  rintro (σ | ⟨i, ρ⟩)
  · exact hb σ
  · exact hc i ρ

/-- The function of a symbol with regular entries is a solution over `S`. -/
theorem action_solution {S : Alphabet} (hs : PrimeSet S) {L : Labels} {B : L → RowRing S}
    (reg : ∀ l, RegularOperator S (B l)) : SolutionOn S (action hs B) := by
  apply (familyIff hs _).mp
  unfold action
  exact (family hs).sum_mem fun l _ => (familyIff hs _).mpr
    (I4Descenso.PrintedRotation.regularRowSolution hs (reg l) (seedSpaceAllowed (seedMem l.val)))

/-- **The input of Theorem `fixedorder` for (`thintuple`)**, from `Adapted`: roots of unity
`ζ_i = rootVal p (gs i)` of `p`-power order (Lemma `rotcopies`) such that the entries of
`𝐲, 𝐟(ζ_{i+1} z) − 𝐟(ζ_1 z)` are solutions over `S` with independent classes. -/
theorem tupleInput_adapted {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    {B : Fin a ⊕ Fin r → L → RowRing S} {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B) (k' : ℕ) :
    ∃ (gs : Fin (k' + 1) → Rot p) (e : ℕ), (∀ i, rootVal p (gs i) ^ (p ^ e) = 1) ∧
      TupleInput S (gT (fun σ => action hs (B (Sum.inl σ))) (fun ρ => action hs (B (Sum.inr ρ)))
        (fun i => rootVal p (gs i))) := by
  have hpp : p.Prime := hs p hp
  have solF : ∀ j, SolutionOn S (action hs (B j)) := fun j => action_solution hs (ad.regular j)
  obtain ⟨gs, -, hgs⟩ := independentRotations hpp hs (fun ρ => solF (Sum.inr ρ)) k'
  choose n hn using fun i => rootVal_pow (gs i)
  refine ⟨gs, ∑ i, n i, fun i => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i))
    rw [hm, pow_add, pow_mul, hn i, one_pow]
  unfold TupleInput
  refine ⟨fun x => ?_, tuple_indep hpp _ _ gs hgs ad.fixed
    (ad.independent.comp Sum.inl Sum.inl_injective) ad.free⟩
  rcases x with σ | ⟨i, ρ⟩
  · exact solF (Sum.inl σ)
  · apply (familyIff hs _).mp
    exact (family hs).sub_mem
      ((familyIff hs _).mpr (rotatedSolution hpp (solF (Sum.inr ρ)) (gs i.succ)))
      ((familyIff hs _).mpr (rotatedSolution hpp (solF (Sum.inr ρ)) (gs ⟨0, Nat.succ_pos k'⟩)))

/-! ### Prefixes -/

theorem coe_sub_poly (P Q : Polynomial K) : ((P - Q : Polynomial K) : Series) = P - Q :=
  map_sub Polynomial.coeToPowerSeries.ringHom P Q

theorem natDegree_comp_CX_le (D : Polynomial K) (z : K) {m : ℕ} (h : D.natDegree ≤ m) :
    (D.comp (Polynomial.C z * Polynomial.X)).natDegree ≤ m := by
  refine (Polynomial.natDegree_comp_le).trans ?_
  have h1 : (Polynomial.C z * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le z Polynomial.X).trans Polynomial.natDegree_X_le
  calc D.natDegree * (Polynomial.C z * Polynomial.X).natDegree ≤ m * 1 :=
        Nat.mul_le_mul h h1
    _ = m := mul_one m

/-- **Common denominator for (`thintuple`).** If `D·P = N` for the prefixes `P` of the list,
then the prefixes of (`thintuple`) have one denominator `Dp`, `Dp(0) ≠ 0`, with degrees at most
`(s + k'r + 1)·2m`. -/
theorem pre_gT {p : ℕ} {s r k' : ℕ} (gs : Fin (k' + 1) → Rot p) (Py : Fin s → Series)
    (Pf : Fin r → Series) (D : Polynomial K) (Ny : Fin s → Polynomial K)
    (Nf : Fin r → Polynomial K) (m : ℕ) (hD0 : D.eval 0 ≠ 0) (hDm : D.natDegree ≤ m)
    (hNy : ∀ σ, (Ny σ).natDegree ≤ m) (hNf : ∀ ρ, (Nf ρ).natDegree ≤ m)
    (hy : ∀ σ, (D : Series) * Py σ = (Ny σ : Series))
    (hf : ∀ ρ, (D : Series) * Pf ρ = (Nf ρ : Series)) :
    ∃ (Dp : Polynomial K) (Np : Fin s ⊕ (Fin k' × Fin r) → Polynomial K),
      Dp.eval 0 ≠ 0 ∧ Dp.natDegree ≤ (s + k' * r + 1) * (2 * m) ∧
      (∀ i, (Np i).natDegree ≤ (s + k' * r + 1) * (2 * m)) ∧
      ∀ i, (Dp : Series) * gT Py Pf (fun i => rootVal p (gs i)) i = (Np i : Series) := by
  let Dc : Fin (k' + 1) → Polynomial K := fun j =>
    D.comp (Polynomial.C (rootVal p (gs j)) * Polynomial.X)
  let Nc : Fin (k' + 1) → Fin r → Polynomial K := fun j ρ =>
    (Nf ρ).comp (Polynomial.C (rootVal p (gs j)) * Polynomial.X)
  have hR : ∀ j ρ, (Dc j : Series) * PowerSeries.rescale (rootVal p (gs j)) (Pf ρ) =
      (Nc j ρ : Series) := by
    intro j ρ
    have h := congrArg (PowerSeries.rescale (rootVal p (gs j))) (hf ρ)
    rw [map_mul] at h
    show ((D.comp (Polynomial.C (rootVal p (gs j)) * Polynomial.X) : Polynomial K) : Series) *
        PowerSeries.rescale (rootVal p (gs j)) (Pf ρ) =
      (((Nf ρ).comp (Polynomial.C (rootVal p (gs j)) * Polynomial.X) : Polynomial K) : Series)
    rw [← rotatePolynomial, ← rotatePolynomial]
    exact h
  have hDc0 : ∀ j, (Dc j).eval 0 ≠ 0 := fun j => by
    simpa [Dc, Polynomial.eval_comp] using hD0
  have hDcm : ∀ j, (Dc j).natDegree ≤ m := fun j => natDegree_comp_CX_le D _ hDm
  have hNcm : ∀ j ρ, (Nc j ρ).natDegree ≤ m := fun j ρ => natDegree_comp_CX_le _ _ (hNf ρ)
  let i0 : Fin (k' + 1) := ⟨0, Nat.succ_pos k'⟩
  let Dx : Fin s ⊕ (Fin k' × Fin r) → Polynomial K :=
    Sum.elim (fun _ => D) (fun x => Dc x.1.succ * Dc i0)
  let Nx : Fin s ⊕ (Fin k' × Fin r) → Polynomial K :=
    Sum.elim Ny (fun x => Dc i0 * Nc x.1.succ x.2 - Dc x.1.succ * Nc i0 x.2)
  have hx : ∀ x, (Dx x : Series) * gT Py Pf (fun i => rootVal p (gs i)) x = (Nx x : Series) := by
    rintro (σ | ⟨i, ρ⟩)
    · exact hy σ
    · have h1 := hR i.succ ρ
      have h2 := hR i0 ρ
      show ((Dc i.succ * Dc i0 : Polynomial K) : Series) *
          (PowerSeries.rescale (rootVal p (gs i.succ)) (Pf ρ) -
            PowerSeries.rescale (rootVal p (gs i0)) (Pf ρ)) =
        ((Dc i0 * Nc i.succ ρ - Dc i.succ * Nc i0 ρ : Polynomial K) : Series)
      rw [Polynomial.coe_mul, coe_sub_poly, Polynomial.coe_mul, Polynomial.coe_mul]
      linear_combination (Dc i0 : Series) * h1 - (Dc i.succ : Series) * h2
  have hDx0 : ∀ x, (Dx x).eval 0 ≠ 0 := by
    rintro (σ | ⟨i, ρ⟩)
    · exact hD0
    · show (Dc i.succ * Dc i0).eval 0 ≠ 0
      rw [Polynomial.eval_mul]
      exact mul_ne_zero (hDc0 _) (hDc0 _)
  have hDxm : ∀ x, (Dx x).natDegree ≤ 2 * m := by
    rintro (σ | ⟨i, ρ⟩)
    · show D.natDegree ≤ 2 * m
      omega
    · show (Dc i.succ * Dc i0).natDegree ≤ 2 * m
      have := (Polynomial.natDegree_mul_le (p := Dc i.succ) (q := Dc i0))
      have := hDcm i.succ
      have := hDcm i0
      omega
  have hNxm : ∀ x, (Nx x).natDegree ≤ 2 * m := by
    rintro (σ | ⟨i, ρ⟩)
    · show (Ny σ).natDegree ≤ 2 * m
      have := hNy σ
      omega
    · show (Dc i0 * Nc i.succ ρ - Dc i.succ * Nc i0 ρ).natDegree ≤ 2 * m
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · have := (Polynomial.natDegree_mul_le (p := Dc i0) (q := Nc i.succ ρ))
        have := hDcm i0
        have := hNcm i.succ ρ
        omega
      · have := (Polynomial.natDegree_mul_le (p := Dc i.succ) (q := Nc i0 ρ))
        have := hDcm i.succ
        have := hNcm i0 ρ
        omega
  have hcard : (Finset.univ : Finset (Fin s ⊕ (Fin k' × Fin r))).card = s + k' * r := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
  have hsum : ∀ t : Finset (Fin s ⊕ (Fin k' × Fin r)),
      (∏ x ∈ t, Dx x).natDegree ≤ (s + k' * r) * (2 * m) := by
    intro t
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc ∑ x ∈ t, (Dx x).natDegree ≤ t.card • (2 * m) :=
          Finset.sum_le_card_nsmul _ _ _ fun x _ => hDxm x
      _ ≤ (s + k' * r) * (2 * m) := by
          rw [smul_eq_mul, ← hcard]
          exact Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.subset_univ t))
  refine ⟨∏ x, Dx x, fun x => Nx x * ∏ y ∈ Finset.univ.erase x, Dx y, ?_, ?_, fun x => ?_,
    fun x => ?_⟩
  · rw [Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun x _ => hDx0 x
  · exact (hsum Finset.univ).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  · have h1 := Polynomial.natDegree_mul_le (p := Nx x) (q := ∏ y ∈ Finset.univ.erase x, Dx y)
    have h2 := hsum (Finset.univ.erase x)
    have h3 := hNxm x
    calc (Nx x * ∏ y ∈ Finset.univ.erase x, Dx y).natDegree
        ≤ (Nx x).natDegree + (∏ y ∈ Finset.univ.erase x, Dx y).natDegree := h1
      _ ≤ 2 * m + (s + k' * r) * (2 * m) := Nat.add_le_add h3 h2
      _ = (s + k' * r + 1) * (2 * m) := by ring
  · rw [← Finset.mul_prod_erase Finset.univ Dx (Finset.mem_univ x), Polynomial.coe_mul,
      Polynomial.coe_mul, mul_right_comm, hx x]

/-- Choice of data along a filter. -/
theorem choose_eventually {α : Type*} [Nonempty α] {P : ℝ → α → Prop}
    (h : ∀ᶠ H : ℝ in atTop, ∃ x, P H x) : ∃ X : ℝ → α, ∀ᶠ H : ℝ in atTop, P H (X H) := by
  have hall : ∀ H : ℝ, ∃ x : α, (∃ y, P H y) → P H x := by
    intro H
    by_cases hH : ∃ y, P H y
    · exact ⟨hH.choose, fun _ => hH.choose_spec⟩
    · exact ⟨Classical.arbitrary α, fun h' => absurd h' hH⟩
  choose X hX using hall
  refine ⟨X, ?_⟩
  filter_upwards [h] with H hH
  exact hX H hH

/-! ### The adapted list -/

/-- **The share of `p` in `𝐲`** (printed paragraph "The share of `p` in `𝐲`", from (F2) of
Section `rotinv`), as a named hypothesis: on the supports of the symbols of `𝐲`,
`c_y log s − C_y ≤ ν_p(s) log p`. -/
def ShareP {S : Alphabet} {L : Labels} {a r : ℕ} (B : Fin a ⊕ Fin r → L → RowRing S) (pS : S) :
    Prop :=
  ∃ cy Cy : ℝ, 0 < cy ∧ ∀ σ, ∀ u ∈ symSupport (B (Sum.inl σ)),
    cy * Real.log u - Cy ≤ (u.factorization pS : ℝ) * Real.log ((pS : ℕ) : ℝ)

/-- **Proposition `thinrank` for an adapted list**, in the form `RankShape` consumed by the proof
of Lemma `thintransfer`. Hypotheses: the list is adapted at `p`, `α ≠ 0`, the trace is finite,
the prefixes are rational with denominators of degree `o(H)` (`PrefixShape`), and the share of
`p` in `𝐲` (`ShareP`). -/
theorem rankShape_of_adapted {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    {B : Fin a ⊕ Fin r → L → RowRing S} {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B)
    {α : K} (hα : α ≠ 0) {g : ℕ} (xt : Fin g → S → ℝ)
    (htr : limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt)
    (hpre : PrefixShape hs B) (hsh : ShareP B ⟨p, hp⟩) :
    RankShape hs B ⟨p, hp⟩ xt α := by
  obtain ⟨gs, e, hζ, hg⟩ := tupleInput_adapted hs hp ad r
  obtain ⟨cy, Cy, hcy, hF2⟩ := hsh
  have hc0 : (0 : ℝ) < min (1 / 2) (cy / 2) := lt_min (by norm_num) (by linarith)
  unfold RankShape
  refine ⟨p ^ e, min (1 / 2) (cy / 2), pow_pos (hs p hp).pos e, hc0, min_le_left _ _,
    fun d hd => ?_⟩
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
  exact ⟨Ef, clean S (listSupport B) ⟨p, hp⟩ (p ^ e) (min (1 / 2) (cy / 2)) J H, h1,
    clean_sub_wit S _ _ _ _ _ _, h4, h3⟩

end
end CandidateI.Thin.Comp
