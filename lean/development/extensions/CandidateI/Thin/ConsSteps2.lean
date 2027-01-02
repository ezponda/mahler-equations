import CandidateI.Thin.ConsSteps
import CandidateI.Thin.FinalMain

/-!
# Corollary `steps` (Corollary 9.5) for symbols with entries `X^u / P`

Article I, `papers/I/thin.tex`, proof of Corollary `steps`: the symbol of `(θ^j F_l)(z^n)` has the
single entry `X^{ν(n)} / P_l^{(j)}`, `P_l^{(j)} = 1 − ∑_i a_{l,i} b_i^j X^{ν(b_i)}`, and
"expanding the reciprocal geometrically, every supported dilation has the form `n ∏ b_i^{k_i}`".
Here that step is proved for every list whose entries are `0` or `X^u Q` with
`Q (1 − ∑_k c_k X^{e_k}) = 1`, `e_k ≠ 0` (`InverseEntry`), and the corollary follows from
`trace_steps` and Theorem `thin`. The identification of the symbol of `(θ^j F_l)(z^n)`
(Corollaries `scalar` and `jetcor`) is not formalized here.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset CandidateI.Thin.Final
open scoped Classical

namespace CandidateI.Thin.Cons
noncomputable section

variable {S : Alphabet}

theorem index_pos (hs : PrimeSet S) (a : S →₀ ℕ) : 0 < index S a :=
  Finset.prod_pos fun p _ => pow_pos (hs p p.2).pos _

theorem two_le_index (hs : PrimeSet S) {e : S →₀ ℕ} (he : e ≠ 0) : 2 ≤ index S e := by
  obtain ⟨p, hp⟩ : ∃ p, e p ≠ 0 := by
    by_contra h
    exact he (Finsupp.ext fun p => by_contra fun hp => h ⟨p, hp⟩)
  calc 2 ≤ (p : ℕ) := (hs p p.2).two_le
    _ ≤ (p : ℕ) ^ e p := Nat.le_self_pow hp _
    _ ≤ index S e := by
        unfold index
        exact Finset.single_le_prod (fun (q : S) _ => Nat.one_le_pow _ _ (hs q.1 q.2).pos)
          (Finset.mem_univ p)

theorem index_smul (n : ℕ) (e : S →₀ ℕ) : index S (n • e) = index S e ^ n := by
  unfold index
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, mul_comm, pow_mul]

theorem index_sum_smul {ι : Type} (s : Finset ι) (e : ι → S →₀ ℕ) (n : ι → ℕ) :
    index S (∑ k ∈ s, n k • e k) = ∏ k ∈ s, index S (e k) ^ n k := by
  refine Finset.induction_on s ?_ ?_
  · simp [index]
  · intro k s hk ih
    rw [Finset.sum_insert hk, indexAdd, index_smul, ih, Finset.prod_insert hk]

/-- **The geometric expansion**: if `Q (1 − ∑_k c_k X^{e_k}) = 1` with `e_k ≠ 0`, every
exponent `a` with `[X^a]Q ≠ 0` is `∑_k n_k e_k`. -/
theorem inv_support (hs : PrimeSet S) {m : ℕ} (e : Fin m → S →₀ ℕ) (he : ∀ k, e k ≠ 0)
    (c : Fin m → K) (Q : RowRing S)
    (hQ : Q * (1 - ∑ k, MvPowerSeries.C (c k) * MvPowerSeries.monomial (e k) (1 : K)) = 1) :
    ∀ a, MvPowerSeries.coeff a Q ≠ 0 → ∃ n : Fin m → ℕ, a = ∑ k, n k • e k := by
  have hs' : Q * ∑ k, MvPowerSeries.C (c k) * MvPowerSeries.monomial (e k) (1 : K) =
      ∑ k, MvPowerSeries.C (c k) * (Q * MvPowerSeries.monomial (e k) (1 : K)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hQ' : Q = 1 + ∑ k, MvPowerSeries.C (c k) * (Q * MvPowerSeries.monomial (e k) (1 : K)) := by
    linear_combination hQ + hs'
  have hcoeff : ∀ a, MvPowerSeries.coeff a Q = (if a = 0 then 1 else 0) +
      ∑ k, c k * (if e k ≤ a then MvPowerSeries.coeff (a - e k) Q else 0) := by
    intro a
    conv_lhs => rw [hQ']
    rw [map_add, MvPowerSeries.coeff_one, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_mul_monomial]
    split_ifs <;> simp
  suffices H : ∀ N, ∀ a, index S a = N → MvPowerSeries.coeff a Q ≠ 0 →
      ∃ n : Fin m → ℕ, a = ∑ k, n k • e k from fun a ha => H _ a rfl ha
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a haN ha
    by_cases h0 : a = 0
    · exact ⟨0, by simp [h0]⟩
    rw [hcoeff a] at ha
    simp only [h0, ↓reduceIte, zero_add] at ha
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    have hle : e k ≤ a := by
      by_contra hle
      simp only [hle, ↓reduceIte, mul_zero] at hk
      exact hk rfl
    simp only [hle, ↓reduceIte] at hk
    have hk' : MvPowerSeries.coeff (a - e k) Q ≠ 0 := right_ne_zero_of_mul hk
    have ha' : index S a = index S (a - e k) * index S (e k) := by
      rw [← indexAdd, tsub_add_cancel_of_le hle]
    have hlt : index S (a - e k) < N := by
      rw [← haN, ha']
      exact lt_mul_of_one_lt_right (index_pos hs _) (two_le_index hs (he k))
    obtain ⟨n, hn⟩ := ih _ hlt (a - e k) rfl hk'
    refine ⟨n + Pi.single k 1, ?_⟩
    conv_lhs => rw [← tsub_add_cancel_of_le hle, hn]
    simp [add_smul, Finset.sum_add_distrib, Pi.single_apply]

variable {m : ℕ}

/-- Entries of the symbols in the proof of Corollary `steps`: `0`, or `X^u Q` with
`Q (1 − ∑_k c_k X^{e_k}) = 1` (the reciprocal of `P_l^{(j)}`, times `X^{ν(n)}`). -/
def InverseEntry (e : Fin m → S →₀ ℕ) (B : RowRing S) : Prop :=
  B = 0 ∨ ∃ (u : S →₀ ℕ) (c : Fin m → K) (Q : RowRing S),
    Q * (1 - ∑ k, MvPowerSeries.C (c k) * MvPowerSeries.monomial (e k) (1 : K)) = 1 ∧
    B = MvPowerSeries.monomial u (1 : K) * Q

/-- **Every supported dilation is `f ∏_k s(e_k)^{n_k}`** with `f` in a finite set. -/
theorem listSupport_inverse (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (e : Fin m → S →₀ ℕ) (he : ∀ k, e k ≠ 0)
    (hA : ∀ i l, InverseEntry e (A i l)) :
    ∃ F : Finset ℕ, (∀ f ∈ F, f ≠ 0) ∧ ∀ t ∈ listSupport A,
      ∃ f ∈ F, ∃ n : Fin m → ℕ, t = (∏ k, index S (e k) ^ n k) * f := by
  have hu : ∀ i l, ∃ u : S →₀ ℕ, ∀ a, MvPowerSeries.coeff a (A i l) ≠ 0 →
      ∃ n : Fin m → ℕ, a = u + ∑ k, n k • e k := by
    intro i l
    rcases hA i l with h0 | ⟨u, c, Q, hQ, hB⟩
    · exact ⟨0, fun a ha => by rw [h0, map_zero] at ha; exact absurd rfl ha⟩
    · refine ⟨u, fun a ha => ?_⟩
      rw [hB, MvPowerSeries.coeff_monomial_mul] at ha
      split_ifs at ha with hle
      · rw [one_mul] at ha
        obtain ⟨n, hn⟩ := inv_support hs e he c Q hQ (a - u) ha
        exact ⟨n, by rw [← hn, add_tsub_cancel_of_le hle]⟩
      · exact absurd rfl ha
  choose u hu using hu
  refine ⟨Finset.univ.image (fun il : I × L => index S (u il.1 il.2)), ?_, ?_⟩
  · intro f hf
    obtain ⟨il, -, rfl⟩ := Finset.mem_image.mp hf
    exact (index_pos hs _).ne'
  · rintro t ⟨i, l, a, h, rfl⟩
    obtain ⟨n, hn⟩ := hu i l a h
    refine ⟨index S (u i l), Finset.mem_image_of_mem _ (Finset.mem_univ (i, l)), n, ?_⟩
    rw [hn, indexAdd, index_sum_smul, mul_comm]

/-- **Corollary `steps`, the trace**, for lists with entries `X^u / P`. -/
theorem trace_inverse (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (e : Fin m → S →₀ ℕ) (he : ∀ k, e k ≠ 0)
    (hA : ∀ i l, InverseEntry e (A i l)) {p : ℕ} (hp : p ∈ S) (c : ℕ)
    (hc : ∀ k, ¬ p ∣ index S (e k) → ∃ r, index S (e k) = c ^ r) :
    trace A p ⊆ {Fam.xvec S c} ∧ ((∀ k, p ∣ index S (e k)) → trace A p = ∅) := by
  obtain ⟨F, hF, hsupp⟩ := listSupport_inverse hs A e he hA
  exact trace_steps hs A (fun k => index S (e k)) (fun k => two_le_index hs (he k)) hp c hc F hF
    hsupp

/-- **Corollary `steps`, (a) and (c)**, for lists of regular symbols with entries `X^u / P`. -/
theorem steps_inverse (hs : PrimeSet S) {L : Labels} {I : Type} [Fintype I]
    (A : I → L → RowRing S) (reg : ∀ i j, RegularOperator S (A i j))
    (e : Fin m → S →₀ ℕ) (he : ∀ k, e k ≠ 0) (hA : ∀ i l, InverseEntry e (A i l))
    {p : ℕ} (hp : p ∈ S) (c : ℕ) (hc : ∀ k, ¬ p ∣ index S (e k) → ∃ r, index S (e k) = c ^ r)
    (E : Type) [Field E] [NumberField E] (v : I4Descenso.Place E)
    (φ : K →+* I4Descenso.evaluationField v) (α : K) (nz : α ≠ 0) (lt : ‖φ α‖ < 1)
    (y : I → I4Descenso.evaluationField v) (hy : ∀ i, Absolute φ (φ α) (action hs (A i)) (y i)) :
    PartA φ A α y ∧ PartC φ A α y := by
  obtain ⟨F, hF, hsupp⟩ := listSupport_inverse hs A e he hA
  exact steps_of_thin thin_ac_proved hs A reg (fun k => index S (e k))
    (fun k => two_le_index hs (he k)) hp c hc F hF hsupp E v φ α nz lt y hy

end
end CandidateI.Thin.Cons
