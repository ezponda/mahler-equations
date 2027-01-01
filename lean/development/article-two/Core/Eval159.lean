import Core.Program159
import Core.Desc123

noncomputable section
namespace II159
open MvPolynomial
variable {R : Type} [CommRing R] {n : ℕ}

def toPoly (R : Type) [CommRing R] (n : ℕ) :
    MvPolynomial (Option (Fin n)) R →+* MvPolynomial (Fin n) (PowerSeries R) :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp PowerSeries.C)
    (fun u => u.elim (MvPolynomial.C PowerSeries.X) MvPolynomial.X)

theorem coeff_toPoly (p : MvPolynomial (Option (Fin n)) R) (d : Fin n →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k ((toPoly R n p).coeff d) = p.coeff (d.optionElim k) := by
  induction p using MvPolynomial.induction_on generalizing d k with
  | C a =>
    have eq : 0 = d.optionElim k ↔ d = 0 ∧ k = 0 := by
      simpa only [ne_eq,not_or,not_not,eq_comm] using
        (not_congr (Finsupp.optionElim_ne_zero_iff k d))
    simp only [toPoly,eval₂Hom_C,RingHom.comp_apply,coeff_C,eq,apply_ite,
      PowerSeries.coeff_C,map_zero]
    split_ifs <;> first | rfl | grind
  | add p q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq]
  | mul_X p i ih =>
    rw [map_mul]
    cases i with
    | none =>
      have eq : d.optionElim k - Finsupp.single none 1 = d.optionElim (k-1) := by
        ext u; cases u <;> simp
      have ex : toPoly R n (X none) = C PowerSeries.X := by simp [toPoly]
      rw [ex,mul_comm _ (C PowerSeries.X),coeff_C_mul,mul_comm PowerSeries.X,coeff_mul_X',eq]
      have e := PowerSeries.coeff_mul_X_pow' ((toPoly R n p).coeff d) 1 k
      simp only [pow_one] at e
      rw [e,ih]
      simp [Finsupp.mem_support_iff,Nat.one_le_iff_ne_zero]
    | some i =>
      have eq : d.optionElim k - Finsupp.single (some i) 1 =
          (d - Finsupp.single i 1).optionElim k := by
        ext u; cases u <;> simp [Finsupp.single_apply]
      have ex : toPoly R n (X (some i)) = X i := by simp [toPoly]
      rw [ex,coeff_mul_X',coeff_mul_X',eq]
      by_cases hu : d i = 0 <;> simp [Finsupp.mem_support_iff,hu,ih]

theorem descend {K k : Type} [Field K] [Field k] {D : ℕ}
    (f : R →+* K) (hf : Function.Injective f) (g : R →+* k)
    (x : MvPolynomial (Fin n) (PowerSeries R))
    (h : II122.bounded (toPoly K n) D (MvPolynomial.map (PowerSeries.map f) x)) :
    II122.bounded (toPoly k n) D (MvPolynomial.map (PowerSeries.map g) x) := by
  obtain ⟨P,e,b⟩ := h
  let c (u : Option (Fin n) →₀ ℕ) := PowerSeries.coeff (u none) (x.coeff u.some)
  have hc (u) : f (c u) = P.coeff u := by
    unfold c
    rw [← PowerSeries.coeff_map,← coeff_map,← e,coeff_toPoly,Finsupp.optionElim_some]
  let Q : MvPolynomial (Option (Fin n)) k := ∑ u ∈ P.support, monomial u (g (c u))
  have eq (u) : Q.coeff u = g (c u) := by
    simp only [Q,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
    split
    · rfl
    · next hu =>
      have hz := hf ((hc u).trans ((notMem_support_iff.mp hu).trans (map_zero f).symm))
      rw [hz,map_zero]
  refine ⟨Q,?_,le_trans ?_ b⟩
  · ext d a
    rw [coeff_toPoly,eq,coeff_map,PowerSeries.coeff_map]
    simp [c]
  · apply Finset.sup_le
    intro u hu
    apply MvPolynomial.le_totalDegree
    by_contra hn
    have hz := hf ((hc u).trans ((notMem_support_iff.mp hn).trans (map_zero f).symm))
    exact mem_support_iff.mp hu (by rw [eq,hz,map_zero])

end II159
