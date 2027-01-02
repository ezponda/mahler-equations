import CandidateI.Thin.FinalPrefix
import CandidateI.Thin.FinalShare
import CandidateI.Thin.CompAdapted
import CandidateI.Thin.CompShare

/-!
# Theorem `thin` of Article I: Proposition `thinrank` for every adapted list

Article I, `papers/I/thin.tex`, "The share of `p` in `𝐲`" and Proposition `thinrank`.

* `shareP`: `log s(a) ≤ C + C' a_p` on the supports of the symbols of the functions fixed by the
  rotations of `p`-power order.
* `rankShape`: `RankShape` for every adapted list, without further hypotheses.
-/

set_option autoImplicit false

open ArticleI ArticleI.Manuscript I4Base.Operators Finset
open CandidateI.Thin.Comp
open scoped Classical

namespace CandidateI.Thin.Final
noncomputable section

variable {S : Alphabet} {L : Labels} {a r : ℕ} {B : Fin a ⊕ Fin r → L → RowRing S}

/-- **The share of `p` in `𝐲`.** -/
theorem shareP (hs : PrimeSet S) {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B) :
    ShareP B ⟨p, hp⟩ := by
  obtain ⟨T, h, D, ht, sec, M, eq⟩ : ∃ (T : Alphabet) (h : S ⊆ T) (D : MvPolynomial S K),
      PrimeSet T ∧ MvPolynomial.X (⟨p, hp⟩ : S) ∣ 1 - D ∧
      ∃ M : Fin a → L → MvPolynomial T K, ∀ σ l, ((widen h D : MvPolynomial T K) : RowRing T) *
        I4Descenso.PrintedRotation.widenSymbol h (B (Sum.inl σ) l) = M σ l := by
    obtain ⟨T, h, D, ht, sec, eq⟩ := section_symbol hs ⟨p, hp⟩
      (B := fun σ : Fin a => B (Sum.inl σ)) (fun σ l => ad.regular _ l)
      (fun σ => fixedMod_of_fixedClasses (ad.fixed σ))
    choose M hM using eq
    exact ⟨T, h, D, ht, sec, M, hM⟩
  have sec' : MvPolynomial.X (⟨p, h hp⟩ : T) ∣ 1 - widen h D := by
    have := map_dvd (widen h) sec
    rwa [map_sub, map_one, widen, MvPolynomial.rename_X] at this
  choose C₁ C₂ hC₂ bd using fun x : Fin a × L => share_of_section ht ⟨p, h hp⟩ sec' (eq x.1 x.2)
  let A₁ : ℝ := ∑ x, |C₁ x|
  let A₂ : ℝ := ∑ x, C₂ x + 1
  have hA₂ : 0 < A₂ := by
    have : 0 ≤ ∑ x, C₂ x := sum_nonneg fun x _ => hC₂ x
    simp only [A₂]
    linarith
  have lp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (hs p hp).one_lt)
  refine ⟨Real.log p / A₂, A₁ * Real.log p / A₂, by positivity, ?_⟩
  rintro σ u ⟨l, b, hb, rfl⟩
  have h1 := bd (σ, l) (b.embDomain (Fam.incl h)) fun z => hb ((widen_coeff h _ b).symm.trans z)
  have e1 : (b.embDomain (Fam.incl h)) (⟨p, h hp⟩ : T) = b ⟨p, hp⟩ :=
    Finsupp.embDomain_apply_self (Fam.incl h) b ⟨p, hp⟩
  have e2 : (index S b).factorization p = b ⟨p, hp⟩ := by
    rw [← dil_eq_index, Fam.dil_factorization S hs]
    exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective b (⟨p, hp⟩ : S)
  rw [index_embDomain, e1] at h1
  have h2 : C₁ (σ, l) ≤ A₁ := (le_abs_self _).trans
    (single_le_sum (f := fun x => |C₁ x|) (fun _ _ => abs_nonneg _) (mem_univ (σ, l)))
  have h3 : C₂ (σ, l) ≤ A₂ := by
    have := single_le_sum (f := C₂) (fun x _ => hC₂ x) (mem_univ (σ, l))
    simp only [A₂]
    linarith
  have h4 : Real.log (index S b) ≤ A₁ + (b ⟨p, hp⟩ : ℝ) * A₂ :=
    h1.trans (add_le_add h2 (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
  change Real.log p / A₂ * Real.log (index S b) - A₁ * Real.log p / A₂ ≤
    ((index S b).factorization p : ℝ) * Real.log p
  rw [e2]
  have h5 := mul_le_mul_of_nonneg_left h4 (div_pos lp hA₂).le
  have e3 : Real.log p / A₂ * (A₁ + (b ⟨p, hp⟩ : ℝ) * A₂) =
      A₁ * Real.log p / A₂ + (b ⟨p, hp⟩ : ℝ) * Real.log p := by
    field_simp
  linarith

/-- **Proposition `thinrank` for every adapted list.** -/
theorem rankShape (hs : PrimeSet S) {p : ℕ} (hp : p ∈ S) (ad : Adapted hs p B) {α : K}
    (hα : α ≠ 0) {g : ℕ} (xt : Fin g → S → ℝ)
    (htr : Fam.limSupport S (listSupport B) ∩ {y | y ⟨p, hp⟩ = 0} = Set.range xt) :
    RankShape hs B ⟨p, hp⟩ xt α :=
  rankShape_of_adapted hs hp ad hα xt htr (prefixShape hs ad.regular) (shareP hs hp ad)

end
end CandidateI.Thin.Final
