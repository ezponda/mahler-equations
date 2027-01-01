import FilterMultiplicity
import PeriodicFibres
import Mathlib.Algebra.Polynomial.Expand

/-! The interpolated box filters supply the exact degree cap in the signed window. -/
noncomputable section
namespace ArticleI.Manuscript
open Finset Polynomial
open scoped Classical

def boxPolynomial (P : Polynomial ℤ) (H : ℕ) : Polynomial K :=
  expand K H (P.map (Int.castRingHom K))

theorem boxPolynomialFactor (P : Polynomial ℤ) (H budget : ℕ)
    (hH : 0 < H) (hP : P.coeff 0 ≠ 0) (h : (X-1)^budget ∣ P) :
    ∃ W : Polynomial K,
      (boxPolynomial P H : Series) = (1-PowerSeries.X^H)^budget * (W : Series) ∧
      budget*H + W.natDegree = H*P.natDegree := by
  obtain ⟨Q,hQ⟩ := h
  let W := (-1)^budget * boxPolynomial Q H
  have fact : boxPolynomial P H = (1-X^H)^budget * W := by
    have expand_eq (F : Polynomial ℤ) :
        boxPolynomial F H = (expand K H).toRingHom (F.map (Int.castRingHom K)) := rfl
    simp only [W,expand_eq]
    conv_lhs => rw [hQ]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_one, map_mul, map_pow, map_sub, map_one,
      AlgHom.toRingHom_eq_coe]
    change (expand K H X - 1)^budget * expand K H (Q.map (Int.castRingHom K)) =
      (1-X^H)^budget * ((-1)^budget * expand K H (Q.map (Int.castRingHom K)))
    rw [expand_X]
    rw [← mul_assoc, ← mul_pow]
    ring
  have nz : boxPolynomial P H ≠ 0 := by
    intro eq
    have z := congrArg (fun F : Polynomial K => F.coeff 0) eq
    apply hP
    simpa [boxPolynomial, coeff_expand hH, Polynomial.coeff_map] using z
  have nd : (1-X^H : Polynomial K).natDegree = H := by
    rw [natDegree_sub]
    simpa using (natDegree_X_pow_sub_C (n := H) (r := (1 : K)))
  refine ⟨W, ?_, ?_⟩
  · rw [fact]
    simp
  · have deg := congrArg Polynomial.natDegree fact
    rw [natDegree_mul (fun bad => nz (fact.trans (by simp [bad])))
      (fun bad => nz (fact.trans (by simp [bad]))), natDegree_pow, nd] at deg
    simpa [boxPolynomial, natDegree_expand, Polynomial.natDegree_map_eq_of_injective
      (f := Int.castRingHom K) (Int.cast_injective (α := K)), mul_comm] using deg.symm

/-- Independently construct each congruence filter, then clear the assigned
periodic fibres at the exact cap given by its polynomial degree. The cover
and its divisibilities are inputs. -/
theorem interpolatedPeriodicFibres {ι π : Type}
    (I : Finset ι) (positions : Finset π) (cover : ι → π)
    (placed : ∀ i ∈ I, cover i ∈ positions)
    (H budget : π → ℕ) (hH : ∀ j ∈ positions, 0 < H j)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (N : ℕ)
    (period dilate order : ι → ℕ) (u : ι → ℕ → K)
    (positive : ∀ i ∈ I, 0 < dilate i)
    (divides : ∀ i ∈ I, period i * dilate i ∣ H (cover i))
    (per : ∀ i ∈ I, ∀ n : ℕ, u i (n+period i) = u i n)
    (cap : ∀ j ∈ positions, ∑ i ∈ I with cover i = j, (order i+1) ≤ budget j) :
    let f := fun i => V (dilate i) (euler (order i)
      (PowerSeries.mk (fun n => if n = 0 then 0 else u i n)))
    ∃ (P : π → Polynomial ℤ) (Q : π → Polynomial K),
      (∀ j ∈ positions, 0 < (P j).coeff 0 ∧
        (P j).natDegree ≤ (∏ p ∈ S, p^(N+1))*(budget j+1) ∧
        ∀ e ∈ (P j).support, e ≠ 0 → ∀ p ∈ S,
          e * (H j / p^(H j).factorization p) ≡ 1 [MOD p^(N+1)]) ∧
      (∀ j ∈ positions, (Q j).natDegree ≤ H j*(P j).natDegree) ∧
      (∀ j ∈ positions,
        (boxPolynomial (P j) (H j) : Series) * (∏ i ∈ I with cover i = j, f i) =
          (Q j : Series)) ∧
      ∀ n, PowerSeries.coeff n ((∏ j ∈ positions, (boxPolynomial (P j) (H j) : Series)) *
          (∏ i ∈ I, f i)) =
        ∑ l ∈ positions.finsuppAntidiag n with (∀ j ∈ positions, l j ≤ H j*(P j).natDegree),
          ∏ j ∈ positions, (Q j).coeff (l j) := by
  dsimp only
  choose bound make using fun j : π => boxFilter (budget j) N S prime
  have existsAt (j : π) (hj : j ∈ positions) := make j (H j) (hH j hj)
  choose p hp using existsAt
  let P (j : π) : Polynomial ℤ := if hj : j ∈ positions then p j hj else 0
  have props (j : π) (hj : j ∈ positions) := hp j hj
  have get (j : π) (hj : j ∈ positions) :
      ∃ W : Polynomial K, (boxPolynomial (P j) (H j) : Series) =
        (1-PowerSeries.X^(H j))^(budget j) * (W : Series) ∧
        budget j * H j + W.natDegree = H j * (P j).natDegree := by
    rw [show P j = p j hj by simp [P,hj]]
    exact boxPolynomialFactor _ _ _ (hH j hj) (props j hj).1.ne' (props j hj).2.1
  choose w hw using get
  let W (j : π) : Polynomial K := if hj : j ∈ positions then w j hj else 0
  have ident (j : π) (hj : j ∈ positions) :
      (boxPolynomial (P j) (H j) : Series) =
        (1-PowerSeries.X^(H j))^(budget j) * (W j : Series) := by
    simpa only [W,dif_pos hj] using (hw j hj).1
  have degree (j : π) (hj : j ∈ positions) :
      budget j * H j + (W j).natDegree = H j * (P j).natDegree := by
    simpa only [W,dif_pos hj] using (hw j hj).2
  obtain ⟨Q,hq,hl,hr⟩ := filteredPeriodicFibres I positions cover placed H budget hH W
    period dilate order u positive divides per cap
  refine ⟨P,Q,?_,fun j hj => degree j hj ▸ hq j hj, ?_,?_⟩
  · intro j hj
    simpa only [P,dif_pos hj] using ⟨(props j hj).1,(props j hj).2.2.1,(props j hj).2.2.2.2⟩
  · intro j hj
    rw [ident j hj]
    exact hl j hj
  · intro n
    rw [prod_congr rfl ident,hr]
    congr 1
    ext l
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    exact ⟨fun h j hj => degree j hj ▸ h j hj,
      fun h j hj => (degree j hj).symm ▸ h j hj⟩

end ArticleI.Manuscript
