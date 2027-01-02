import CandidateI.Thin.ConsSteps2
import CandidateI.Thin.ConsPowers

/-!
# Corollary `steps` (Corollary 9.5) as printed, for the functions `F_l(z^n)`

Article I, `papers/I/thin.tex`, Corollary `steps` and its proof, case `j = 0`. The solution
`F ∈ zK[[z]]` of `F(z) = Θ(z) + ∑_i a_i F(z^{b_i})` is `F_B` for the symbol with the single entry
`1/P` at the seed `Θ`, `P = 1 − ∑_i a_i X^{ν(b_i)}` (`action_single_eq`, by the uniqueness of
normalized solutions, `ArticleI.uniqueness`), and `F(z^n)` is `F` of `X^{ν(n)}/P`
(`V_action`, from `PowerBasis.shiftEq`). `steps_printed`: with `S` enlarged inside the proof by `p`,
the prime factors of the `b_i` and of the `n`, the trace statement and (a), (c); `steps_printed_ev`
adds (b) from Lemma `ev`. The seeds are the stable `basisSeed θ` (`ι` and every `Θ_{k,χ}`).
The Euler derivatives `θ^j F_l` are in `ConsEuler` (they solve an equation of the same form).
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset CandidateI.Thin.Final
open BetaI
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

variable {S : Alphabet} {m : ℕ}

/-- `P = 1 − ∑_k c_k X^{e_k}`. -/
def stepsOp (e : Fin m → S →₀ ℕ) (c : Fin m → K) : MvPolynomial S K :=
  1 - ∑ k, MvPolynomial.C (c k) * MvPolynomial.monomial (e k) 1

theorem coe_stepsOp (e : Fin m → S →₀ ℕ) (c : Fin m → K) :
    ((stepsOp e c : MvPolynomial S K) : RowRing S) =
      1 - ∑ k, MvPowerSeries.C (c k) * MvPowerSeries.monomial (e k) (1 : K) := by
  have h1 : ((stepsOp e c : MvPolynomial S K) : RowRing S) =
      ((1 : MvPolynomial S K) : RowRing S) -
        ((∑ k, MvPolynomial.C (c k) * MvPolynomial.monomial (e k) 1 : MvPolynomial S K) :
          RowRing S) :=
    map_sub MvPolynomial.coeToMvPowerSeries.ringHom _ _
  have h2 : ((∑ k, MvPolynomial.C (c k) * MvPolynomial.monomial (e k) 1 : MvPolynomial S K) :
      RowRing S) = ∑ k, ((MvPolynomial.C (c k) * MvPolynomial.monomial (e k) 1 :
        MvPolynomial S K) : RowRing S) :=
    map_sum MvPolynomial.coeToMvPowerSeries.ringHom _ _
  rw [h1, h2, MvPolynomial.coe_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_monomial]

theorem constantCoeff_stepsOp {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) (c : Fin m → K) :
    MvPolynomial.constantCoeff (stepsOp e c) = 1 := by
  simp [stepsOp, MvPolynomial.constantCoeff_monomial, he]

theorem applyOp_sum {ι : Type} (s : Finset ι) (P : ι → MvPolynomial S K) (f : Series) :
    applyOp S (∑ k ∈ s, P k) f = ∑ k ∈ s, applyOp S (P k) f := by
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, opZero]
  · intro k s hk ih
    rw [Finset.sum_insert hk, Finset.sum_insert hk, opAdd, ih]

theorem applyOp_stepsOp (e : Fin m → S →₀ ℕ) (c : Fin m → K) (f : Series) :
    applyOp S (stepsOp e c) f = f - ∑ k, c k • V (index S (e k)) f := by
  unfold stepsOp
  rw [opSub, opOne, applyOp_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.C_mul_monomial, mul_one, CandidateI.TwoForms.applyOp_monomial]

/-- **Corollary `scalar` for `steps`**: the normalized solution of `F = Θ + ∑_k c_k F(z^{s(e_k)})`
is `F_B` for the symbol with the single entry `Q = 1/P` at the seed `Θ`. -/
theorem action_single_eq (hs : PrimeSet S) {L : Labels} {θ : Option Label} (hθ : θ ∈ L)
    {e : Fin m → S →₀ ℕ} (he : ∀ k, e k ≠ 0) (c : Fin m → K) {Q : RowRing S}
    (hQ : (stepsOp e c : RowRing S) * Q = 1) {F : Series}
    (hF0 : PowerSeries.constantCoeff F = 0)
    (hF : F = basisSeed θ + ∑ k, c k • V (index S (e k)) F) :
    F = action hs (fun j : L => if j.val = θ then Q else 0) := by
  have hP0 : stepsOp e c ≠ 0 := fun h => by
    have := constantCoeff_stepsOp he c
    rw [h, map_zero] at this
    exact zero_ne_one this
  have heq : ∀ j : L, ((stepsOp e c : MvPolynomial S K) : RowRing S) *
      (if j.val = θ then Q else 0) =
      ((if j.val = θ then 1 else 0 : MvPolynomial S K) : RowRing S) := by
    intro j
    by_cases hj : j.val = θ
    · simp only [hj, ↓reduceIte, hQ, MvPolynomial.coe_one]
    · simp only [hj, ↓reduceIte, mul_zero, MvPolynomial.coe_zero]
  refine ArticleI.uniqueness hs hP0 (by rw [hF0, action_zero]) ?_
  rw [action_clear hs _ (stepsOp e c) _ heq, applyOp_stepsOp]
  have h1 : F - ∑ k, c k • V (index S (e k)) F = basisSeed θ := sub_eq_iff_eq_add.mpr hF
  rw [h1]
  unfold expression
  rw [Finset.sum_eq_single (⟨θ, hθ⟩ : L)]
  · simp only [↓reduceIte, opOne]
  · intro j _ hj
    have hj' : j.val ≠ θ := fun h => hj (Subtype.ext h)
    simp only [hj', ↓reduceIte, opZero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `F(z^n)` is `F` of `X^{ν(n)} B`. -/
theorem V_action (hs : PrimeSet S) {L : Labels} (B : L → RowRing S) {n : ℕ} (u : S →₀ ℕ)
    (hu : index S u = n) :
    V n (action hs B) = action hs (fun j => MvPowerSeries.monomial u (1 : K) * B j) := by
  rw [← PowerBasis.shiftEq hs B (fun _ => u) n hu]
  congr 1
  funext j
  simp [PowerBasis.shift, PowerBasis.term, MvPolynomial.coe_monomial]

/-- **The symbols of the list `(F_{l_i}(z^{n_i}))_i`**, over an alphabet containing `p`, the prime
factors of the `b_k` and of the `n_i`. -/
theorem steps_symbols {H : Type} [Fintype H] (b : Fin m → ℕ) (hb : ∀ k, 2 ≤ b k) {p : ℕ} (hp : p.Prime)
    (θ : H → Option Label) (a : H → Fin m → K) (F : H → Series)
    (hF0 : ∀ l, PowerSeries.constantCoeff (F l) = 0)
    (hF : ∀ l, F l = basisSeed (θ l) + ∑ k, a l k • V (b k) (F l))
    {I : Type} [Fintype I] (l : I → H) (n : I → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ∃ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (A : I → L → RowRing S)
      (e : Fin m → S →₀ ℕ), p ∈ S ∧ (∀ k, index S (e k) = b k) ∧ (∀ k, e k ≠ 0) ∧
      (∀ i j, RegularOperator S (A i j)) ∧ (∀ i j, InverseEntry e (A i j)) ∧
      ∀ i, action hs (A i) = V (n i) (F (l i)) := by
  set S : Alphabet := insert p (Finset.univ.biUnion (fun k => (b k).primeFactors) ∪
    Finset.univ.biUnion (fun i => (n i).primeFactors)) with hSdef
  have hs : PrimeSet S := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp
    rcases Finset.mem_union.mp hq with h1 | h1
    · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.mp h1
      exact Nat.prime_of_mem_primeFactors hk
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h1
      exact Nat.prime_of_mem_primeFactors hi
  have hbS : ∀ k, ∃ x : S →₀ ℕ, index S x = b k := fun k =>
    indexCovers hs (by have := hb k; omega) fun q hq =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_univ _, hq⟩))
  have hnS : ∀ i, ∃ x : S →₀ ℕ, index S x = n i := fun i =>
    indexCovers hs (hn i) fun q hq =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, hq⟩))
  choose e he using hbS
  choose u hu using hnS
  have he0 : ∀ k, e k ≠ 0 := by
    intro k h0
    have := he k
    rw [h0] at this
    simp [index] at this
    have := hb k
    omega
  set L : Labels := Finset.univ.image θ with hL
  have hθL : ∀ l, θ l ∈ L := fun l => Finset.mem_image_of_mem θ (Finset.mem_univ l)
  have hcc : ∀ l, MvPowerSeries.constantCoeff
      ((stepsOp e (a l) : MvPolynomial S K) : RowRing S) ≠ 0 := by
    intro l
    have h1 := constantCoeff_stepsOp he0 (a l)
    rw [MvPolynomial.constantCoeff_eq] at h1
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
    rw [h1]
    exact one_ne_zero
  set Q : H → RowRing S := fun l => ((stepsOp e (a l) : MvPolynomial S K) : RowRing S)⁻¹
    with hQdef
  have hQ : ∀ l, ((stepsOp e (a l) : MvPolynomial S K) : RowRing S) * Q l = 1 := fun l =>
    MvPowerSeries.mul_inv_cancel _ (hcc l)
  set A : I → L → RowRing S := fun i j =>
    MvPowerSeries.monomial (u i) (1 : K) * (if j.val = θ (l i) then Q (l i) else 0) with hA
  refine ⟨S, hs, L, A, e, Finset.mem_insert_self _ _, he, he0, ?_, ?_, ?_⟩
  · intro i j
    by_cases hj : j.val = θ (l i)
    · refine ⟨MvPolynomial.monomial (u i) 1, stepsOp e (a (l i)),
        constantCoeff_stepsOp he0 _, ?_⟩
      simp only [hA, hj, ↓reduceIte]
      rw [mul_left_comm, hQ, mul_one, MvPolynomial.coe_monomial]
    · refine ⟨0, 1, map_one _, ?_⟩
      simp only [hA, hj, ↓reduceIte, mul_zero, MvPolynomial.coe_zero]
  · intro i j
    by_cases hj : j.val = θ (l i)
    · refine Or.inr ⟨u i, a (l i), Q (l i), ?_, ?_⟩
      · rw [← coe_stepsOp, mul_comm]
        exact hQ (l i)
      · simp only [hA, hj, ↓reduceIte]
    · left
      simp only [hA, hj, ↓reduceIte, mul_zero]
  · intro i
    have hF' : F (l i) = basisSeed (θ (l i)) + ∑ k, a (l i) k • V (index S (e k)) (F (l i)) := by
      simp only [he]
      exact hF (l i)
    rw [action_single_eq hs (hθL (l i)) he0 (a (l i)) (hQ (l i)) (hF0 (l i)) hF',
      V_action hs _ (u i) (hu i)]

/-- **Corollary `steps` as printed** (case `j = 0`): for every finite list of functions
`F_{l_i}(z^{n_i})`, the trace at `p` of their symbols lies in `{x(c)}` (empty if `p` divides every
`b_k`), and (a), (c) of Theorem `thin` hold for their values at every place `v` of every number
field with `|α|_v < 1`, `α ≠ 0`; in particular the rank-and-ideal statement for the functions. -/
theorem steps_printed {H : Type} [Fintype H] (b : Fin m → ℕ) (hb : ∀ k, 2 ≤ b k) {p : ℕ} (hp : p.Prime)
    (c : ℕ) (hc : ∀ k, ¬ p ∣ b k → ∃ r, b k = c ^ r)
    (θ : H → Option Label) (a : H → Fin m → K) (F : H → Series)
    (hF0 : ∀ l, PowerSeries.constantCoeff (F l) = 0)
    (hF : ∀ l, F l = basisSeed (θ l) + ∑ k, a l k • V (b k) (F l))
    {I : Type} [Fintype I] (l : I → H) (n : I → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ∃ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (A : I → L → RowRing S),
      p ∈ S ∧ (∀ i j, RegularOperator S (A i j)) ∧ (∀ i, action hs (A i) = V (n i) (F (l i))) ∧
      trace A p ⊆ {Fam.xvec S c} ∧ ((∀ k, p ∣ b k) → trace A p = ∅) ∧
      ∀ (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
        (φ : K →+* I4Descenso.evaluationField v) (α : K), α ≠ 0 → ‖φ α‖ < 1 →
        ∀ y : I → I4Descenso.evaluationField v,
          (∀ i, Absolute φ (φ α) (V (n i) (F (l i))) (y i)) →
          PartA φ A α y ∧ PartC φ A α y ∧
          I4Descenso.Specialization.RankAndIdeal φ (fun i => V (n i) (F (l i))) α y := by
  obtain ⟨S, hs, L, A, e, hpS, he, he0, reg, hA, hid⟩ :=
    steps_symbols b hb hp θ a F hF0 hF l n hn
  have hc' : ∀ k, ¬ p ∣ index S (e k) → ∃ r, index S (e k) = c ^ r := fun k hk => by
    rw [he] at hk ⊢
    exact hc k hk
  obtain ⟨tr1, tr2⟩ := trace_inverse hs A e he0 hA hpS c hc'
  refine ⟨S, hs, L, A, hpS, reg, hid, tr1, fun hall => tr2 fun k => by rw [he]; exact hall k, ?_⟩
  intro E _ _ v φ α nz lt y hy
  have hy' : ∀ i, Absolute φ (φ α) (action hs (A i)) (y i) := fun i => by rw [hid i]; exact hy i
  obtain ⟨hPA, hPC⟩ := steps_inverse hs A reg e he0 hA hpS c hc' E v φ α nz lt y hy'
  have hR := rankAndIdeal_of_partA hs A reg φ α y hPA
  have hfun : (fun i => action hs (A i)) = fun i => V (n i) (F (l i)) := funext hid
  rw [hfun] at hR
  exact ⟨hPA, hPC, hR⟩

/-- **Corollary `steps` as printed, (b)**, from Lemma `ev` (as `thin_of_ev`). -/
theorem steps_printed_ev (hev : ∀ S : Alphabet, PrimeSet S → MinimalSumsHypothesis S) {H : Type} [Fintype H]
    (b : Fin m → ℕ) (hb : ∀ k, 2 ≤ b k) {p : ℕ} (hp : p.Prime)
    (c : ℕ) (hc : ∀ k, ¬ p ∣ b k → ∃ r, b k = c ^ r)
    (θ : H → Option Label) (a : H → Fin m → K) (F : H → Series)
    (hF0 : ∀ l, PowerSeries.constantCoeff (F l) = 0)
    (hF : ∀ l, F l = basisSeed (θ l) + ∑ k, a l k • V (b k) (F l))
    {I : Type} [Fintype I] (l : I → H) (n : I → ℕ) (hn : ∀ i, 1 ≤ n i) :
    ∃ (S : Alphabet) (hs : PrimeSet S) (L : Labels) (A : I → L → RowRing S),
      (∀ i, action hs (A i) = V (n i) (F (l i))) ∧
      ∀ (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
        (φ : K →+* I4Descenso.evaluationField v) (α : K), α ≠ 0 → ‖φ α‖ < 1 →
        ∀ y : I → I4Descenso.evaluationField v,
          (∀ i, Absolute φ (φ α) (V (n i) (F (l i))) (y i)) →
          PartA φ A α y ∧ PartB φ A α y ∧ PartC φ A α y := by
  obtain ⟨S, hs, L, A, e, hpS, he, he0, reg, hA, hid⟩ :=
    steps_symbols b hb hp θ a F hF0 hF l n hn
  have hc' : ∀ k, ¬ p ∣ index S (e k) → ∃ r, index S (e k) = c ^ r := fun k hk => by
    rw [he] at hk ⊢
    exact hc k hk
  obtain ⟨F', hF', hsupp⟩ := listSupport_inverse hs A e he0 hA
  refine ⟨S, hs, L, A, hid, ?_⟩
  intro E _ _ v φ α nz lt y hy
  have hy' : ∀ i, Absolute φ (φ α) (action hs (A i)) (y i) := fun i => by rw [hid i]; exact hy i
  exact steps_of_thin_all (thin_of_ev hev) hs A reg (fun k => index S (e k))
    (fun k => two_le_index hs (he0 k)) hpS c hc' F' hF' hsupp E v φ α nz lt y hy'

end
end CandidateI.Thin.Cons
