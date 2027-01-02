import CandidateI.Thin.FinalTransfer
import CandidateI.Thin.CompFinal2
import CandidateI.Thin.ArithPrinted3

/-!
# Theorem `thin` of Article I: the interfaces for the proof of Lemma `thintransfer`

Article I, `papers/I/thin.tex`, Section `thinplan` (Tails, Order of choices) and Lemma
`thintransfer`. This module contains definitions, and the shared dilation expansion.

* `symExp hs B`: the expansion of `F_B = Σ_Θ u_Θ · seed_Θ` into complete terms of dilation `s`:
  `term s = Σ_Θ ([X^a] B_Θ) seed_Θ(z^s)` for `s = s(a)`. Its tail at `B = H/M^{|S|+2}` is the
  tail `𝐲°`, `𝐟°` of the paper.
* `LocalNorm φ`: the properties of the place used in the arithmetic half, for a normalization
  of the norm for which the product formula has the exponent `[E:ℚ]`.
* `PrefixShape`: the prefixes are rational with a common denominator of degree `o(H)`.
* `RankShape`: Proposition `thinrank` for the adapted list, with the packets.
* `SeriesAt`, `CountAt`, `SeriesShape`: the truncated series over `E` and the first count of
  Lemma `shortmultiple`.
-/

set_option autoImplicit false
open ArticleI ArticleI.Manuscript I4Contacto I4Base.Operators Finset NumberField Filter
open CandidateI.Thin.Comp CandidateI.Thin.Arith
open scoped Classical PowerSeries

namespace CandidateI.Thin.Final
noncomputable section

/-! ### The expansion into complete terms -/

section Expansion
variable {S : Alphabet} {L : Labels}

/-- The coefficient of a symbol at the exponent `a` with `s(a) = s` (zero if there is none). -/
def symCoeff (C : RowRing S) (s : ℕ) : K :=
  if h : ∃ a, index S a = s then MvPowerSeries.coeff h.choose C else 0

theorem symCoeff_index (hs : PrimeSet S) (C : RowRing S) (a : S →₀ ℕ) :
    symCoeff C (index S a) = MvPowerSeries.coeff a C := by
  have h : ∃ b, index S b = index S a := ⟨a, rfl⟩
  have e : symCoeff C (index S a) = MvPowerSeries.coeff h.choose C := dite_eq_left h
  rw [e, indexInj hs h.choose_spec]

/-- The dilations `s(a)` with `[X^a] B_Θ ≠ 0` for some `Θ`. -/
def symSupport (B : L → RowRing S) : Set ℕ :=
  {n | ∃ l a, MvPowerSeries.coeff a (B l) ≠ 0 ∧ n = index S a}

/-- The complete term of dilation `s` of `F_B`. -/
def symTerm (B : L → RowRing S) (s : ℕ) : Series :=
  ∑ l : L, symCoeff (B l) s • V s (basisSeed l.val)

theorem coeff_symTerm (B : L → RowRing S) (s n : ℕ) :
    PowerSeries.coeff n (symTerm B s) =
      ∑ l : L, symCoeff (B l) s * if s ∣ n then PowerSeries.coeff (n / s) (basisSeed l.val) else 0 := by
  unfold symTerm V
  rw [map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul]

theorem operate_coeff (hs : PrimeSet S) (C : RowRing S) (f : Series) {n : ℕ} (hn : 0 < n) :
    PowerSeries.coeff n (operateRow hs C f) =
      ∑ s ∈ n.divisors, symCoeff C s * PowerSeries.coeff (n / s) f := by
  obtain ⟨b, y, hy, rfl⟩ := factorIndex hs hn
  rw [← profileCoeff, operateRow_profile hs _ _ hy, MvPowerSeries.coeff_mul]
  have inj : Set.InjOn (fun x : (S →₀ ℕ) × (S →₀ ℕ) => index S x.1) (antidiagonal b) := by
    intro x hx x' hx' e
    have e1 : x.1 = x'.1 := indexInj hs e
    have h := mem_antidiagonal.mp (mem_coe.mp hx)
    have h' := mem_antidiagonal.mp (mem_coe.mp hx')
    refine Prod.ext e1 ?_
    rw [← h', e1] at h
    exact add_left_cancel h
  have val : ∀ x ∈ antidiagonal b, index S b * y / index S x.1 = index S x.2 * y := by
    intro x hx
    apply Nat.div_eq_of_eq_mul_left (indexPos hs x.1)
    rw [← mem_antidiagonal.mp hx, indexAdd]
    ring
  have sub : (antidiagonal b).image (fun x => index S x.1) ⊆ (index S b * y).divisors := by
    intro s h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    refine Nat.mem_divisors.mpr ⟨(profileDivides hs hy _ _).mpr ?_, hn.ne'⟩
    rw [← mem_antidiagonal.mp hx]
    exact le_self_add
  rw [← sum_subset sub, sum_image inj]
  · refine sum_congr rfl fun x hx => ?_
    rw [symCoeff_index hs, profileCoeff, val x hx]
  · intro s h1 h2
    have z : symCoeff C s = 0 := by
      refine dite_eq_right ?_
      rintro ⟨a, rfl⟩
      refine h2 (mem_image.mpr ⟨(a, b - a), ?_, rfl⟩)
      exact mem_antidiagonal.mpr (add_tsub_cancel_of_le
        ((profileDivides hs hy _ _).mp (Nat.mem_divisors.mp h1).1))
    rw [z, zero_mul]

/-- **The expansion of `F_B` into complete terms.** -/
def symExp (hs : PrimeSet S) (B : L → RowRing S) : DilExp (symSupport B) (action hs B) where
  term := symTerm B
  term_supp s n h := by
    rw [coeff_symTerm] at h
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero h
    constructor
    · have h1 := left_ne_zero_of_mul hl
      unfold symCoeff at h1
      split_ifs at h1 with hc
      · exact ⟨l, hc.choose, h1, hc.choose_spec.symm⟩
      · exact absurd rfl h1
    · by_contra hn
      rw [ite_eq_right hn, mul_zero] at hl
      exact hl rfl
  coeff_eq n hn := by
    unfold action
    rw [map_sum]
    simp_rw [operate_coeff hs _ _ hn, coeff_symTerm]
    rw [sum_comm]
    refine sum_congr rfl fun s h => sum_congr rfl fun l _ => ?_
    rw [ite_eq_left (Nat.mem_divisors.mp h).1]

theorem symSupport_sub {I : Type} (B : I → L → RowRing S) (j : I) :
    symSupport (B j) ⊆ listSupport B := by
  rintro n ⟨l, a, h, e⟩
  exact ⟨j, l, a, h, e⟩

end Expansion

/-! ### The place -/

/-- The properties of the norm `‖φ(·)‖` used in the arithmetic half of Lemma `thintransfer`. -/
structure LocalNorm {F : Type} [NormedField F] (φ : K →+* F) : Prop where
  integral_le : ∀ (E : IntermediateField ℚ K) [NumberField E] (x : E), IsIntegral ℤ x →
    ‖φ (x : K)‖ ≤ max 1 (house x)
  nat_lower : ∀ m : ℕ, 0 < m → (m : ℝ)⁻¹ ≤ ‖(m : F)‖
  liou : ∀ (E : IntermediateField ℚ K) [NumberField E] (y : 𝓞 E), (y : E) ≠ 0 →
    Real.exp (-(Module.finrank ℚ E * max 0 (Real.log (house (y : E))))) ≤ ‖φ ((y : E) : K)‖

/-! ### The interfaces -/

section Shapes
variable {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
  (B : Fin a ⊕ Fin r → L → RowRing S)

/-- The tail of the function `j` of the list at the scale `H` (`B = H/M^{|S|+2}`). -/
def tail (H : ℝ) (j : Fin a ⊕ Fin r) : Series := tailB (symExp hs (B j)) (Fam.Bscale S H)

/-- The prefixes at the scale `H` are rational with a common denominator, `D(0) ≠ 0`, of
degree `o(H)`. -/
def PrefixShape : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℝ in atTop,
    ∃ (D : Polynomial K) (N : Fin a ⊕ Fin r → Polynomial K) (m : ℕ),
      D.eval 0 ≠ 0 ∧ D.natDegree ≤ m ∧ (∀ j, (N j).natDegree ≤ m) ∧
      (∀ j, (D : Series) * (action hs (B j) - tail hs B H j) = (N j : Series)) ∧
      (m : ℝ) ≤ δ * H

/-- The density `c₀ = 9/(672 q ⌈200 π q/η⌉)`. -/
def dens (q : ℕ) (η : ℝ) : ℝ := 9 / (672 * q * ⌈200 * Real.pi * q / η⌉₊)

/-- `c₁ = c₀/(k (t-r)! ((k-1)r)!^{1/k})` with `t = a + r`, `k = r + 1`. -/
def rankC (q : ℕ) (η : ℝ) (a r : ℕ) : ℝ :=
  dens q η / (((r + 1 : ℕ) : ℝ) * ((a + r - r).factorial : ℝ) *
    (((r + 1 - 1) * r).factorial : ℝ) ^ (1 / ((r + 1 : ℕ) : ℝ)))

/-- `d^{t - r/k}`. -/
def rankX (d a r : ℕ) : ℝ := (d : ℝ) ^ (((a + r : ℕ) : ℝ) - (r : ℝ) / ((r + 1 : ℕ) : ℝ))

/-- **Proposition `thinrank` for the adapted list**, with the packets of Lemma `thinpack` for the
same set `𝓔 = Ef`. The constants `q`, `c` depend only on the list. -/
def RankShape (pS : S) {g : ℕ} (xt : Fin g → S → ℝ) (α : K) : Prop :=
  ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ c ≤ 1 / 2 ∧ ∀ d : ℕ, 0 < d →
    ∃ J₀ : ℝ, ∀ J : ℝ, J₀ < J → ∀ N : ℕ, 0 < N → ∀ τ ν κ : ℕ → ℝ,
      Fam.FamChoice S (listSupport B) pS xt c N τ ν κ → ∀ σ η : ℝ, 0 < σ → 0 < η → η < 1 / 10 →
      (400 * (4 * (((r + 2) * d : ℕ) : ℝ) + 1) * q / η) ^ 2 ≤ N →
      ∀ᶠ H : ℝ in atTop,
        (∀ j : Fin N, NRAt σ H (fun i => Fam.Dfun S (Fam.bprime S pS xt (ν j) (τ j) (κ j) i)
          (Real.log H))) →
        ∃ (Ef : Finset ℕ) (Cl : Set ℕ), (∀ j ∈ Ef, (j : ℝ) ≤ H) ∧
          Cl ⊆ Fam.wit S (listSupport B) J H ∧
          (∀ j ∈ Ef, ∀ j' ∈ Ef, ∀ n ∈ Sums (Fam.wit S (listSupport B) J H) ((r + 2) * d),
            ∀ n' ∈ Sums (Fam.wit S (listSupport B) J H) ((r + 2) * d),
            |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| ≤ scaleG H →
              |((j + n : ℕ) : ℝ) - ((j' + n' : ℕ) : ℝ)| < η * scaleG H / 50 ∧
                (q : ℤ) ∣ (n : ℤ) - n' ∧
                (n ∈ Sums Cl ((r + 2) * d) → n' ∈ Sums Cl ((r + 2) * d) → j + n = j' + n')) ∧
          rankC q η a r * (H / scaleG H) * rankX d a r ≤
            Module.finrank K (Submodule.span K (Set.range
              fun p : (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d) =>
                ob (pk (pfSet Ef (Fam.wit S (listSupport B) J H) ((r + 2) * d) (⌊2 * J * H⌋₊ + 1))
                    (scaleG H) (J * H)) α
                  (PowerSeries.X ^ (p.1.1 : ℕ) * (ynu (fun σ' => tail hs B H (Sum.inl σ')) p.1.2 *
                    fmu (fun ρ => tail hs B H (Sum.inr ρ)) p.2.2))))

variable {F : Type} [NormedField F] (φ : K →+* F) (α : K)
  (E : IntermediateField ℚ K) [NumberField E]

/-- The realization of `E`. -/
def resE : E →+* F := φ.comp (algebraMap E K)

/-- The values `ξ` of the list. -/
def valXi : Fin a ⊕ Fin r → F := values51 φ α fun j => action hs (B j)

/-- **The truncated series over `E`** at the scale `H`: `yE`, `fE` are the tails, with
denominators, houses and growth, and `τ_y`, `τ_f` are the values of the prefixes. -/
structure SeriesAt (αE : E) (J KT : ℝ) (e : ℕ) (H : ℕ) (yE : Fin a → E⟦X⟧) (fE : Fin r → E⟦X⟧)
    (τy : Fin a → E) (τf : Fin r → E) (QT : ℕ) (hT Bv : ℝ) : Prop where
  y_tail : ∀ σ, PowerSeries.map (algebraMap E K) (yE σ) = tail hs B H (Sum.inl σ)
  f_tail : ∀ ρ, PowerSeries.map (algebraMap E K) (fE ρ) = tail hs B H (Sum.inr ρ)
  QT_pos : 1 ≤ QT
  QT_log : Real.log QT ≤ KT * Real.log H
  hT_one : 1 ≤ hT
  hT_le : hT ≤ Real.exp (KT * Real.log H)
  Bv_one : 1 ≤ Bv
  Bv_le : Bv ≤ Real.exp (KT * Real.log H)
  y_den : ∀ σ, DenB QT 1 hT 0 (⌊2 * J * H⌋₊ + 1) (yE σ)
  f_den : ∀ ρ, DenB QT 1 hT 0 (⌊2 * J * H⌋₊ + 1) (fE ρ)
  y_poly : ∀ σ, PolyB (resE φ E) Bv e (yE σ)
  f_poly : ∀ ρ, PolyB (resE φ E) Bv e (fE ρ)
  y_val : ∀ σ, valXi hs B φ α (Sum.inl σ) - resE φ E (τy σ) = evalA (resE φ E) αE (yE σ)
  f_val : ∀ ρ, valXi hs B φ α (Sum.inr ρ) - resE φ E (τf ρ) = evalA (resE φ E) αE (fE ρ)

/-- **The first count of Lemma `shortmultiple`** at the scale `H`, uniformly in `R₀`: the integer
`Q ≤ e^{CH}` clearing the translated monomials, and for every nonconstant integral `R₀` of degree
at most `u` a box of cofactors of degree `≤ 2d - deg R₀`. -/
def CountAt (αE : E) (d u : ℕ) (C ρ ε K₃ : ℝ) (H : ℕ) (τy : Fin a → E) (τf : Fin r → E) : Prop :=
  ∃ Q : ℕ, 0 < Q ∧ Real.log Q ≤ C * H ∧
    ∀ R₀ : MvPolynomial (Fin a ⊕ Fin r) (𝓞 E), 0 < R₀.totalDegree → R₀.totalDegree ≤ u →
      ∃ (m b : ℕ) (Vbox : (Fin m → Fin (b + 1)) → MvPolynomial (Fin a ⊕ Fin r) E) (Yb : ℝ),
        Function.Injective Vbox ∧
        (∀ z, ‖MvPolynomial.eval₂Hom (resE φ E) (valXi hs B φ α) (Vbox z)‖ ≤ Yb) ∧
        2 * Yb ≤ Real.exp (K₃ * H) ∧
        (m : ℝ) = Module.finrank ℚ E *
          ((a + r + 2 * d - R₀.totalDegree).choose (a + r) : ℝ) ∧
        (C + 2) * H ≤ Real.log (b + 1 : ℝ) ∧
        ∀ Ef : Finset ℕ, (∀ j ∈ Ef, (j : ℝ) ≤ H) → ∀ (N : ℕ)
          (sel : Fin N → (↥Ef × Sym (Option (Fin a)) d) × (Fin (r + 1) × Expo r d)),
          Function.Injective (fun i => ((sel i).1, (sel i).2.2)) →
          Real.log ((univ.image (fun z : (Fin N → Fin (⌊Real.exp (ρ * scaleG H)⌋₊ + 1)) ×
              (Fin m → Fin (b + 1)) =>
            psiMap Q αE τy τf (fun i => ((sel i).1.1 : ℕ)) (fun i => (sel i).1.2)
              (fun i => (sel i).2.2) (I4Contacto.boxVec N ⌊Real.exp (ρ * scaleG H)⌋₊ z.1) -
              MvPolynomial.map (algebraMap (𝓞 E) E) R₀ * Vbox z.2)).card : ℝ) ≤
          Module.finrank ℚ E * ((C + 2) * H + (ell R₀ + ε * H)) *
            ((a + r + 2 * d).choose (a + r) : ℝ)

end Shapes

/-- **The arithmetic data for the adapted list.** The field `E ⊃ E₀`, `a_α` and `C` are chosen
before `d`, `u`, `J`, `ρ`; `K_T`, `K_3` and the exponent `e` before `ε` and the scale. -/
def SeriesShape {S : Alphabet} (hs : PrimeSet S) {L : Labels} {a r : ℕ}
    (B : Fin a ⊕ Fin r → L → RowRing S) (α : K) : Prop :=
  ∀ (E₀ : IntermediateField ℚ K) [NumberField E₀],
    ∃ (E : IntermediateField ℚ K) (_ : NumberField E) (αE : E) (aα : ℕ) (C : ℝ),
      E₀ ≤ E ∧ (αE : K) = α ∧ 0 < aα ∧ IsIntegral ℤ ((aα : E) * αE) ∧ 0 ≤ C ∧
      ∀ (F : Type) [NormedField F] [CompleteSpace F] (φ : K →+* F), LocalNorm φ → ‖φ α‖ < 1 →
      ∀ d u : ℕ, 0 < d → u ≤ d → ∀ J ρ : ℝ, 1 ≤ J → 0 < ρ →
        ∃ (KT K₃ : ℝ) (e : ℕ), 0 ≤ KT ∧ 0 ≤ K₃ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ H : ℕ in atTop,
          ∃ (yE : Fin a → E⟦X⟧) (fE : Fin r → E⟦X⟧) (τy : Fin a → E) (τf : Fin r → E) (QT : ℕ)
            (hT Bv : ℝ), SeriesAt hs B φ α E αE J KT e H yE fE τy τf QT hT Bv ∧
              CountAt hs B φ α E αE d u C ρ ε K₃ H τy τf

end
end CandidateI.Thin.Final
