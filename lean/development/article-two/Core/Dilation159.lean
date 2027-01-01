import Core.Program159
import Core.Common156
noncomputable section
namespace II159
open Finset
variable {R : Type} [CommRing R]

theorem polyExp (p : Polynomial R) (n : ℕ) (hn : n ≠ 0) :
    ∃ q : Polynomial R, q.coeff 0 = p.coeff 0 ∧ q.natDegree ≤ p.natDegree * n ∧
      PowerSeries.expand n hn (p : PowerSeries R) = (q : PowerSeries R) := by
  refine ⟨p.comp (Polynomial.X^n),?_,?_,?_⟩
  · simp [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,hn]
  · exact (Polynomial.natDegree_comp_le ..).trans
      (Nat.mul_le_mul_left _ (Polynomial.natDegree_X_pow_le _))
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp,Polynomial.coe_add,map_add,hp,hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Polynomial.mul_comp,Polynomial.pow_comp,PowerSeries.expand_C]

theorem denom {l : ℕ} [hp : Fact l.Prime] (h p : Polynomial R) (F : PowerSeries R)
    (eq : (h : PowerSeries R)*F = (p : PowerSeries R)) (h0 : h.coeff 0 = 1)
    (B : ℕ) (bh : h.natDegree ≤ B) (bp : p.natDegree ≤ B) (m : ℕ) (hm : 0 < m) (N : ℕ) :
    ∃ D : Polynomial R, D.coeff 0 = 1 ∧ D.natDegree ≤ N*(B*(l^N*m)) ∧
      ∀ s < N, ∃ P : Polynomial R, P.natDegree ≤ (N+1)*(B*(l^N*m)) ∧
        (D : PowerSeries R)* PowerSeries.expand (l^s) (pow_ne_zero _ hp.out.ne_zero)
          (PowerSeries.expand m hm.ne' F) = (P : PowerSeries R) := by
  let L := B*(l^N*m)
  have ex (a : Polynomial R) (ha : a.natDegree ≤ B) (i : Fin N) :
      ∃ b : Polynomial R, b.coeff 0 = a.coeff 0 ∧ b.natDegree ≤ L ∧
        PowerSeries.expand (l^i.val) (pow_ne_zero _ hp.out.ne_zero)
          (PowerSeries.expand m hm.ne' (a : PowerSeries R)) = (b : PowerSeries R) := by
    obtain ⟨c,hc,bc,ec⟩ := polyExp a m hm.ne'
    obtain ⟨b,hb,bb,eb⟩ := polyExp c (l^i.val) (pow_ne_zero _ hp.out.ne_zero)
    refine ⟨b,hb.trans hc,bb.trans ?_,by rw [ec,eb]⟩
    unfold L
    rw [mul_comm (l^N),← mul_assoc]
    exact Nat.mul_le_mul (bc.trans (Nat.mul_le_mul_right _ ha))
      (Nat.pow_le_pow_right hp.out.pos i.isLt.le)
  choose d hd bd ed using ex h bh
  choose a _ ba ea using ex p bp
  have b (s : Finset (Fin N)) : (∏ i ∈ s, d i).natDegree ≤ N*L := by
    apply (Polynomial.natDegree_prod_le ..).trans
    apply (sum_le_sum (s:=s) (fun i _ => bd i)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using card_le_univ s)
  refine ⟨∏ i, d i,?_,b univ,?_⟩
  · change Polynomial.constantCoeff (∏ i, d i) = 1
    have hc (i : Fin N) : Polynomial.constantCoeff (d i) = 1 := (hd i).trans h0
    rw [map_prod]
    simp [hc]
  intro s hs
  let i : Fin N := ⟨s,hs⟩
  refine ⟨(∏ j ∈ univ.erase i, d j)*a i,?_,?_⟩
  · rw [Nat.succ_mul]
    exact (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (b _) (ba i))
  have e := congrArg (PowerSeries.expand (l^i.val) (pow_ne_zero _ hp.out.ne_zero))
    (congrArg (PowerSeries.expand m hm.ne') eq)
  simp only [map_mul,ed i,ea i] at e
  rw [← prod_erase_mul _ d (mem_univ i),Polynomial.coe_mul,mul_assoc,Polynomial.coe_mul]
  exact congrArg (fun x => (∏ j ∈ univ.erase i, d j).toPowerSeries * x) e
end II159
