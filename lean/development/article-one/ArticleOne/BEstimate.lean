import ArticleOne.BCost
import ArticleOne.BApply
noncomputable section
namespace I6B.Elim
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet} {e : S → ℕ} {a r h d M b D x : ℕ}

theorem one_estimate (hs : Bases S) (norm : Normal S M e) (g : S) (hm : 0 < M)
    (w : Fin a → Weight {g.val} M b D) (hi : Independent fun i => (w i).seq)
    (p : Common a) (nz : p ≠ 0) (good : Good h d p)
    (gx : g.val ≤ x) (bx : b*(D+1) ≤ x) (dx : d ≤ x) (mx : M ≤ 2^x) :
    (applyCommon PowerSeries.X (series w) p).order + 1 ≤
      (↑((h+1)*2^singleExp x) : ℕ∞) := by
  let T : Alphabet := {g.val}
  let j : T := ⟨g.val,Finset.mem_singleton_self _⟩
  have one (i : T) : i = j := Subtype.ext (Finset.mem_singleton.mp i.property)
  have st : Bases T := ⟨fun i => by rw [one i]; exact hs.gt g,
    fun i k ne => (ne ((one i).trans (one k).symm)).elim⟩
  have nt : Normal T M (fun _ => e g) := fun i => by rw [one i]; exact norm g
  let Q := MvPolynomial.map includeZ p
  have ne : Q ≠ 0 := ((map_injective includeZ (Polynomial.coe_injective K)).ne nz).trans_eq (map_zero _)
  have sh : Short h Q := by
    intro m n hn
    unfold Q
    rw [coeff_map]
    change PowerSeries.coeff n ((p.coeff m : Polynomial K) : PowerSeries K) = _
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((good.2 m).trans_lt hn)
  have dg : Q.totalDegree ≤ d := by
    apply Finset.sup_le
    intro s mem
    apply le_trans _ good.1
    apply le_totalDegree (s := s)
    apply mem_support_iff.mpr
    intro z
    apply mem_support_iff.mp mem
    unfold Q
    rw [coeff_map,z,map_zero]
  obtain ⟨n,k,t⟩ := one_base st nt j one hm d w hi Q sh ne dg
  have bg := gx.trans (binary _)
  have C : cost j.val b D M d ^ d ≤ 2^singleExp x :=
    bin_pow (bin_mul (bin_mul (bin_mul bg mx) (bin_pow bg bx))
      (bin_succ (bin_mul (dx.trans (binary _)) mx))) dx
  rw [apply_series]
  apply le_trans (add_le_add_left (PowerSeries.order_le _ k) 1)
  exact_mod_cast t.trans (Nat.mul_le_mul_left _ C)

theorem table_zero {P : Table a r} (l : TableBound h d P) (nz : P ≠ 0)
    (zero : P.totalDegree = 0) (y : Fin a → PowerSeries K) (u : Fin r → PowerSeries K) :
    ∃ F : Common a, F ≠ 0 ∧ Good h d F ∧ tableEval P y u = applyCommon PowerSeries.X y F := by
  have E : P = C (P.coeff 0) := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_C]
    split
    · rename_i e; rw [e]
    · rename_i e
      apply coeff_eq_zero_of_totalDegree_lt
      rw [zero,← Finsupp.degree_apply]
      exact Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff m).mp (Ne.symm e))
  have p : P.coeff 0 ≠ 0 := fun h0 => nz (E.trans (by rw [h0,map_zero]))
  obtain ⟨L,H⟩ := l.2 0 (mem_support_iff.mpr p)
  refine ⟨pack h (P.coeff 0),?_,packed_good _ H,?_⟩
  · intro z
    apply p
    rw [← unpack L,z,map_zero]
  rw [apply_series,unpack L,tableEval]
  exact (congrArg (eval₂Hom (eval y) u) E).trans (eval₂Hom_C _ _ _)

theorem price_join {s H : ℕ} {u v w : ℕ∞} (b : H+1 ≤ (h+1)*2^overhead x)
    (le : w ≤ u+v) (l : u+1 ≤ (↑((H+1)*2^singleExp (nextSize x)) : ℕ∞))
    (q : v+1 ≤ (↑((H+1)*2^price s (nextSize x)) : ℕ∞)) :
    w+1 ≤ (↑((h+1)*2^price (s+1) x) : ℕ∞) := by
  have t : w+1 ≤ (u+1)+(v+1) := by
    rw [← add_assoc,add_right_comm u 1 v,add_assoc]
    exact (add_le_add_left le 1).trans (by rw [← add_assoc]; exact le_self_add)
  apply (t.trans (add_le_add l q)).trans
  have aux (n : ℕ) (hn : overhead x+n ≤ price (s+1) x - 1) :
      (H+1)*2^n ≤ (h+1)*2^(price (s+1) x-1) := by
    apply (Nat.mul_le_mul_right _ b).trans
    rw [mul_assoc,← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn)
  have A := aux (singleExp (nextSize x)) (by rw [price]; omega)
  have B := aux (price s (nextSize x)) (by rw [price]; omega)
  have E : (h+1)*2^(price (s+1) x-1)+(h+1)*2^(price (s+1) x-1) =
      (h+1)*2^price (s+1) x := by rw [price,Nat.add_sub_cancel,pow_succ]; ring
  exact_mod_cast (Nat.add_le_add A B).trans E.le
end I6B.Elim
