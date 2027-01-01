import ArticleIFrozen.PolarFiber
import ArticleIFrozen.RotationSubspace
import Mathlib.FieldTheory.RatFunc.AsPolynomial
open Polynomial ArticleI.R2D1
noncomputable section
namespace I4Contacto
variable {K : Type*} [Field K]
abbrev emb := algebraMap K[X] (RatFunc K)
def Reg (a : K) (f : RatFunc K) := f.denom.eval a ≠ 0

lemma ofDvd {a : K} {P Q : K[X]} (d : P ∣ Q) (h : Q.eval a ≠ 0) : P.eval a ≠ 0 := by
  obtain ⟨R,rfl⟩ := d
  rw [eval_mul] at h
  exact left_ne_zero_of_mul h

lemma Reg.add {a : K} {f g : RatFunc K} (h : Reg a f) (k : Reg a g) : Reg a (f+g) :=
  ofDvd (RatFunc.denom_add_dvd f g) (by rw [eval_mul]; exact mul_ne_zero h k)
lemma Reg.mul {a : K} {f g : RatFunc K} (h : Reg a f) (k : Reg a g) : Reg a (f*g) :=
  ofDvd (RatFunc.denom_mul_dvd f g) (by rw [eval_mul]; exact mul_ne_zero h k)
lemma regPoly (a : K) (P : K[X]) : Reg a (emb P) := by
  simp [Reg, emb]
lemma Reg.sub {a : K} {f g : RatFunc K} (h : Reg a f) (k : Reg a g) : Reg a (f-g) := by
  simpa [sub_eq_add_neg] using h.add ((regPoly a (-1)).mul k)

lemma regSum {ι : Type*} [Fintype ι] {a : K} (f : ι → RatFunc K)
    (h : ∀ i, Reg a (f i)) : Reg a (∑ i, f i) := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp [Reg]
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma numeratorZero {a : K} {P Q : K[X]} (hq : Q ≠ 0) (e : Q.eval a = 0)
    (h : Reg a (emb P / emb Q)) : P.eval a = 0 := by
  have t := congrArg (eval a) ((RatFunc.num_mul_eq_mul_denom_iff
    (x := emb P / emb Q) (p := P) hq).mpr rfl)
  rw [eval_mul, eval_mul, e, mul_zero, eq_comm, mul_eq_zero] at t
  exact t.resolve_right h

variable {ι : Type*} [Fintype ι]
def mix (s : ℕ) (A N : ι → K[X]) := ∑ i, A i * (N i).comp (X^s)
def row (k : ℕ) (A : ι → K[X]) := fun i => C ((A i).coeff k)
lemma splitMix {w : K} {A N M : ι → K[X]} (s : ℕ)
    (d : ∀ i, N i - C ((N i).eval w) = (X-C w)*M i)
    (z : ∑ i, C ((N i).eval w)*A i = 0) :
    mix s A N = (X^s-C w)*mix s A M := by
  unfold mix
  rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← z]
  apply Finset.sum_congr rfl
  intro i _
  have t := congrArg (fun P : K[X] => P.comp (X^s)) (d i)
  simp only [sub_comp, C_comp, mul_comp, X_comp] at t
  rw [← mul_left_comm (A i) (X^s-C w), ← mul_sub, sub_eq_iff_eq_add.mp t]
  ring

lemma rowZero {w : K} {A N : ι → K[X]} (k : ℕ)
    (z : ∑ i, C ((N i).eval w)*A i = 0) :
    ∑ i, C ((N i).eval w)*row k A i = 0 := by
  have h := congrArg (fun P : K[X] => P.coeff k) z
  simp only [finsetSum_coeff, coeff_C_mul, coeff_zero] at h
  simp only [row, ← map_mul, ← map_sum, h, map_zero]

lemma cancelMix {w : K} {A N M : ι → K[X]} {s : ℕ} (hs : 0 < s) (D : K[X])
    (d : ∀ i, N i - C ((N i).eval w) = (X-C w)*M i)
    (z : ∑ i, C ((N i).eval w)*A i = 0) :
    emb (mix s A N) / emb (((X-C w)*D).comp (X^s)) =
    emb (mix s A M) / emb (D.comp (X^s)) := by
  rw [splitMix s d z, mul_comp, sub_comp, X_comp, C_comp, map_mul, map_mul,
    mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero (X_pow_sub_C_ne_zero hs w))]

theorem fiberRows [CharZero K] [IsAlgClosed K] {s : ℕ} (hs : 0 < s) {w : K} (hw : w ≠ 0)
    (A : ι → K[X]) (width : ∀ i, (A i).natDegree < s) (k : ℕ)
    (N : ι → K[X]) (D : K[X]) (hd : D ≠ 0)
    (h : ∀ a : K, a^s = w → Reg a (emb (mix s A N) / emb (D.comp (X^s)))) :
    ∀ a : K, a^s = w → Reg a (emb (mix s (row k A) N) / emb (D.comp (X^s))) := by
  by_cases e : D.eval w = 0
  · obtain ⟨B,rfl⟩ := dvd_iff_isRoot.mpr e
    have hb := right_ne_zero_of_mul hd
    have lt : B.natDegree < ((X-C w)*B).natDegree := by
      rw [natDegree_mul (X_sub_C_ne_zero w) hb, natDegree_X_sub_C]
      omega
    have hn : (((X-C w)*B).comp (X^s)) ≠ 0 := by
      intro q
      have u := congrArg natDegree q
      rw [natDegree_comp, natDegree_X_pow, natDegree_zero] at u
      exact (Nat.mul_pos (Nat.zero_lt_of_lt lt) hs).ne' u
    have z : ∑ i, C ((N i).eval w)*A i = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (powerFiber s w)
      · intro a ha
        have ha' := (mem_powerFiber hs).mp ha
        have t := numeratorZero hn (a := a) (by rw [eval_comp,eval_pow,eval_X,ha',e]) (h a ha')
        simpa [mix, eval_finsetSum, eval_comp, ha', mul_comm] using t
      · rw [card_powerFiber hs hw]
        apply lt_of_le_of_lt (b := s-1) _ (by omega)
        apply natDegree_sum_le_of_forall_le
        intro i _
        exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (width i))
    have divs : ∀ i, X-C w ∣ N i - C ((N i).eval w) := by
      intro i
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
    choose M d using divs
    rw [cancelMix hs B d z] at h
    rw [cancelMix hs B d (rowZero k z)]
    exact fiberRows hs hw A width k M B hb h
  · intro a ha
    apply ofDvd (RatFunc.denom_div_dvd _ _)
    rwa [eval_comp,eval_pow,eval_X,ha]
termination_by D.natDegree

lemma mixDiv (s : ℕ) (A N : ι → K[X]) (D : K[X]) :
    emb (mix s A N) / emb (D.comp (X^s)) =
    ∑ i, emb (A i) * (emb ((N i).comp (X^s)) / emb (D.comp (X^s))) := by
  simp [mix, map_sum, Finset.sum_div, mul_div_assoc]

theorem totalRows [CharZero K] [IsAlgClosed K] {s : ℕ} (hs : 0 < s) {w : K} (hw : w ≠ 0)
    (A : ι → K[X]) (width : ∀ i, (A i).natDegree < s) (k : ℕ)
    (F : ι → RatFunc K) (N : ι → K[X]) (D : K[X]) (hd : D ≠ 0)
    (localForm : ∀ a : K, a^s = w → ∀ i, Reg a
      (F i - emb ((N i).comp (X^s)) / emb (D.comp (X^s))))
    (h : ∀ a : K, a^s = w → Reg a (∑ i, emb (A i) * F i)) :
    ∀ a : K, a^s = w → Reg a (∑ i, emb (row k A i) * F i) := by
  have diff (B : ι → K[X]) (a : K) (ha : a^s = w) :
      Reg a ((∑ i, emb (B i) * F i) - emb (mix s B N) / emb (D.comp (X^s))) := by
    rw [mixDiv, ← Finset.sum_sub_distrib]
    apply regSum
    intro i
    rw [← mul_sub]
    exact (regPoly a _).mul (localForm a ha i)
  have t := fiberRows hs hw A width k N D hd (fun a ha => by
    simpa using (h a ha).sub (diff A a ha))
  intro a ha
  simpa using (diff (row k A) a ha).add (t a ha)
