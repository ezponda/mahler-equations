import CandidateII.Mixed.ConstCols

/-!
# Finiteness over `C(x)` of the map of the constant columns

`cRow_int`: every coordinate is integral over the image of the polynomial map given by the rows of
(mixed:chain). The rows are solved in the order (Witt level, position in the chain): the coordinate
`X` of a slot at level `n` satisfies `a^{ℓ^n} X + b^{ℓ^n} X^ℓ ≡` a polynomial in smaller coordinates,
with `a, b ≠ 0`, and the extra letters `ℓ c_d V_d` do not contribute at level `n`.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Mixed

open II105 II150 II151 II156
open scoped Classical

section Cols
variable {K L : Type} [Field K] [CharZero K] [NormedField L] {l q : ℕ} [hp : Fact l.Prime]
  [NormedAlgebra ℚ_[l] L] (j : K →+* L) (hq : 2 ≤ q) {r : ℕ} (Es : Fin r → ConstEq l q)
variable (S : Finset ℕ) (hS : ∀ a ∈ S, SiteOk l q a) (k : ℕ)
variable (C : Type) [Field C] [Algebra (ZMod l) C] [CharP C l]

omit [CharP C l] in
theorem atSite_C (m : ℕ) (x : II119.base l j) :
    II161.atSite C l j m (Polynomial.C x) = RatFunc.C (II159.redCoeffs l j C x) := by
  unfold II161.atSite
  rw [Polynomial.map_C, Polynomial.eval₂_C]

omit [CharP C l] in
theorem redCoeffs_ne {x : ℚ} (h : x.num.natAbs.Coprime l ∧ x.den.Coprime l) :
    RatFunc.C (II159.redCoeffs l j C (ratB j x h.2)) ≠ 0 :=
  (map_ne_zero _).mpr ((ratB_unit j h).map (II159.redCoeffs l j C)).ne_zero

theorem cRow_int (r0 : LocalRows C (cCols j hq Es S hS k).dim)
    (rep : ∀ z, II159.Presents C (cRow j hq Es S hS k ((cCols j hq Es S hS k).index z).1)
      ((cCols j hq Es S hS k).index z).2.val (r0.d z) (r0.p z)) (z : Fin (cCols j hq Es S hS k).dim) :
    IsIntegral (II161.out r0.coords)
      (MvPolynomial.X z : MvPolynomial (Fin (cCols j hq Es S hS k).dim) (RatFunc C)) := by
  let s := cCols j hq Es S hS k
  let lev : Fin s.dim → ℕ := fun z => (s.index z).2.val
  let ps : Fin s.dim → ℕ := fun z => (cEnum Es S k (s.index z).1).2.val
  have psr : ∀ z, ps z < r := fun z => (cEnum Es S k (s.index z).1).2.isLt
  suffices H : ∀ N z, lev z * r + ps z = N → IsIntegral (II161.out r0.coords)
      (MvPolynomial.X z : MvPolynomial (Fin s.dim) (RatFunc C)) from H _ z rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro z hz
    let i := (s.index z).1
    let n : Fin (s.len i) := (s.index z).2
    let low : Fin s.dim → Prop := fun x => lev x < n.val ∨ lev x = n.val ∧ ps x < ps z
    have ihl : ∀ x, low x → IsIntegral (II161.out r0.coords)
        (MvPolynomial.X x : MvPolynomial (Fin s.dim) (RatFunc C)) := by
      intro x hx
      refine ih (lev x * r + ps x) ?_ x rfl
      rw [← hz]
      have h1 := psr x
      rcases hx with hx | ⟨hx, hx'⟩
      · have h2 : (lev x + 1) * r ≤ lev z * r := Nat.mul_le_mul_right r hx
        rw [add_mul, one_mul] at h2
        omega
      · have : lev x = lev z := hx
        rw [this]
        omega
    let y : Fin s.dim → MvPolynomial (Fin s.dim) (RatFunc C) := MvPolynomial.X
    let y' : Fin s.dim → MvPolynomial (Fin s.dim) (RatFunc C) :=
      fun x => if low x then MvPolynomial.X x else 0
    have vy : ∀ (Y : Fin s.dim → MvPolynomial (Fin s.dim) (RatFunc C)) (b : Fin s.count) (m : ℕ),
        (vec s Y b).coeff m = if h : m < s.len b then Y (s.index.symm ⟨b, ⟨m, h⟩⟩) else 0 := by
      intro Y b m
      rw [vec, WittVector.coeff_mk]
    have same : ∀ (b : Fin s.count) (m : ℕ),
        (m < n.val ∨ m = n.val ∧ (cEnum Es S k b).2.val < ps z) →
        (vec s y b).coeff m = (vec s y' b).coeff m := by
      intro b m hm
      rw [vy, vy]
      by_cases h : m < s.len b
      · rw [dite_eq_left h, dite_eq_left h]
        have hl : low (s.index.symm ⟨b, ⟨m, h⟩⟩) := by
          change (s.index (s.index.symm ⟨b, ⟨m, h⟩⟩)).2.val < _ ∨
            (s.index (s.index.symm ⟨b, ⟨m, h⟩⟩)).2.val = _ ∧
              (cEnum Es S k (s.index (s.index.symm ⟨b, ⟨m, h⟩⟩)).1).2.val < _
          rw [Equiv.apply_symm_apply]
          exact hm
        exact (ite_eq_left hl).symm
      · rw [dite_eq_right h, dite_eq_right h]
    have hzi : s.index.symm ⟨i, n⟩ = z := s.index.symm_apply_apply z
    have cy : (vec s y i).coeff n.val = MvPolynomial.X z := by
      rw [vy, dite_eq_left n.isLt]
      exact congrArg MvPolynomial.X hzi
    have cy' : (vec s y' i).coeff n.val = 0 := by
      rw [vy, dite_eq_left n.isLt]
      have hl : ¬ low z := by
        rintro (h | ⟨-, h⟩)
        · exact lt_irrefl _ h
        · exact lt_irrefl _ h
      exact (congrArg y' hzi).trans (ite_eq_right hl)
    have J := II161.ratJump (cRow j hq Es S hS k i) n.val (r0.d z) (r0.p z) (r0.good z) (rep z) y y'
      (fun b m hm => same b m (Or.inl hm))
    have J2 := J.trans (Fintype.sum_sum_type _)
    rw [Fin.sum_univ_three] at J2
    have l1 : (1 : ℕ) ≠ l := hp.out.ne_one.symm
    let co := cEnum Es S k i
    let a' := RatFunc.C (II159.redCoeffs l j C (ratB j (Es co.2).a (aInt Es co.2)))
    let b' := RatFunc.C (II159.redCoeffs l j C (ratB j (Es co.2).b (bInt Es co.2)))
    have ha : a' ≠ 0 := redCoeffs_ne j C (Es co.2).unit_a
    have hb : b' ≠ 0 := redCoeffs_ne j C (Es co.2).unit_b
    have t0 : ∀ u v : MvPolynomial (Fin s.dim) (RatFunc C), (if 1 = 1 ∨ 1 = l then
        MvPolynomial.C (II161.atSite C l j (s.site i) (Polynomial.C
          (ratB j (Es co.2).a (aInt Es co.2)))) ^ (l ^ n.val) *
        (if 1 = l then u ^ l - v ^ l else u - v) else 0) =
        MvPolynomial.C a' ^ (l ^ n.val) * (u - v) := by
      intro u v
      rw [ite_eq_left (Or.inl rfl), ite_eq_right l1, atSite_C]
    have t1 : ∀ u v : MvPolynomial (Fin s.dim) (RatFunc C), (if l = 1 ∨ l = l then
        MvPolynomial.C (II161.atSite C l j (s.site i) (Polynomial.C
          (ratB j (Es co.2).b (bInt Es co.2)))) ^ (l ^ n.val) *
        (if l = l then u ^ l - v ^ l else u - v) else 0) =
        MvPolynomial.C b' ^ (l ^ n.val) * (u ^ l - v ^ l) := by
      intro u v
      rw [ite_eq_left (Or.inr rfl), ite_eq_left rfl, atSite_C]
    have t2 : (if 1 = 1 ∨ 1 = l then
        MvPolynomial.C (II161.atSite C l j (s.site i)
          (if 0 < co.2.val then (1 : Polynomial (II119.base l j)) else 0)) ^ (l ^ n.val) *
        (if 1 = l then (vec s y (cPrev Es S k i)).coeff n.val ^ l -
            (vec s y' (cPrev Es S k i)).coeff n.val ^ l
          else (vec s y (cPrev Es S k i)).coeff n.val - (vec s y' (cPrev Es S k i)).coeff n.val)
        else 0) = 0 := by
      rw [ite_eq_left (Or.inl rfl), ite_eq_right l1]
      by_cases h0 : 0 < co.2.val
      · have hs : (vec s y (cPrev Es S k i)).coeff n.val = (vec s y' (cPrev Es S k i)).coeff n.val := by
          refine same (cPrev Es S k i) n.val (Or.inr ⟨rfl, ?_⟩)
          have h := congrArg (fun z : CSlot Es S k => z.2.val) (cPrev_spec Es S k i)
          have h1 : (cEnum Es S k (cPrev Es S k i)).2.val = co.2.val - 1 := h
          rw [h1]
          change co.2.val - 1 < co.2.val
          omega
        rw [hs, sub_self, mul_zero]
      · have e : II161.atSite C l j (s.site i) (0 : Polynomial (II119.base l j)) = 0 := by
          unfold II161.atSite
          rw [Polynomial.map_zero, Polynomial.eval₂_zero]
        rw [ite_eq_right h0, e, map_zero, zero_pow (pow_pos hp.out.pos _).ne', zero_mul]
    have t3 : ∀ (d : ↥(allLetters Es)) (u : MvPolynomial (Fin s.dim) (RatFunc C)),
        (if d.val = 1 ∨ d.val = l then u else 0) = 0 := fun d u =>
      ite_eq_right (not_or.mpr (letter_ne Es d.property))
    have J4 : r0.coords z - MvPolynomial.aeval (R := RatFunc C) y' (r0.coords z) =
        MvPolynomial.C a' ^ (l ^ n.val) * MvPolynomial.X z +
        MvPolynomial.C b' ^ (l ^ n.val) * MvPolynomial.X z ^ l := by
      have e1 : MvPolynomial.aeval (R := RatFunc C) y (r0.coords z) = r0.coords z :=
        MvPolynomial.aeval_X_left_apply _
      have J3 : MvPolynomial.aeval (R := RatFunc C) y (r0.coords z) -
          MvPolynomial.aeval (R := RatFunc C) y' (r0.coords z) =
          MvPolynomial.C a' ^ (l ^ n.val) *
            ((vec s y i).coeff n.val - (vec s y' i).coeff n.val) +
          MvPolynomial.C b' ^ (l ^ n.val) *
            ((vec s y i).coeff n.val ^ l - (vec s y' i).coeff n.val ^ l) + 0 + 0 :=
        J2.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (t0 _ _) (t1 _ _)) t2)
          (Finset.sum_eq_zero fun d _ => t3 d _))
      rw [e1, cy, cy', sub_zero, zero_pow hp.out.ne_zero, sub_zero, add_zero, add_zero] at J3
      exact J3
    have mem : IsIntegral (II161.out r0.coords) (r0.coords z) :=
      isIntegral_algebraMap (R := II161.out r0.coords)
        (x := ⟨r0.coords z, Algebra.subset_adjoin (Set.mem_range_self z)⟩)
    have I := mem.sub (II161.mask r0.coords low ihl (r0.coords z))
    have J5 : IsIntegral (II161.out r0.coords)
        (algebraMap (RatFunc C) (MvPolynomial (Fin s.dim) (RatFunc C)) (a' ^ (l ^ n.val)) *
          MvPolynomial.X z + ∑ _u : Unit, algebraMap (RatFunc C)
            (MvPolynomial (Fin s.dim) (RatFunc C)) (b' ^ (l ^ n.val)) * MvPolynomial.X z ^ l) := by
      rw [Fintype.sum_unique, MvPolynomial.algebraMap_eq, map_pow, map_pow, ← J4]
      exact I
    let : CharP (MvPolynomial (Fin s.dim) (RatFunc C)) l :=
      (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
        rw [← map_natCast ((MvPolynomial.C : RatFunc C →+* MvPolynomial (Fin s.dim) (RatFunc C)).comp
          RatFunc.C), CharP.cast_eq_zero, map_zero])
    have inv : IsUnit (Matrix.of (fun _ _ => b' ^ (l ^ n.val)) : Matrix Unit Unit (RatFunc C)) := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
      exact (pow_ne_zero _ hb).isUnit
    exact II161.block (l := l) (II161.out r0.coords) _ inv (a' ^ (l ^ n.val))
      (fun _ : Unit => (MvPolynomial.X z : MvPolynomial (Fin s.dim) (RatFunc C))) (fun _ => J5) ()

end Cols

end CandidateII.Mixed
