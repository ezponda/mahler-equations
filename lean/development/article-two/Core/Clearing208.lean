import Core.Height
noncomputable section
namespace II208
open Finset Real II105 II109 MvPolynomial
open scoped NumberField Classical
variable {K : Type} [Field K] [CharZero K]

structure System (K : Type) [Field K] where
  size : ℕ → ℕ
  b : ∀ k, Fin (size k) → K
  M : ∀ k, Matrix (Fin (size k)) (Fin (size (k+1))) K

def System.push (T : System K) (P : MvPolynomial (Fin (T.size 0)) K) :
    (k : ℕ) → MvPolynomial (Fin (T.size k)) K
  | 0 => P
  | k+1 => aeval (linearForm (T.M k) (T.b k)) (T.push P k)

abbrev Term (K : Type) [Field K] := (Polynomial K × Polynomial K) × ℕ
def val (α : K) (s : Term K) := s.1.1.eval (α^s.2) / s.1.2.eval (α^s.2)
def legal (α : K) (R : Finset (Polynomial K × Polynomial K)) (N : Finset ℕ) :=
  (R ×ˢ N).filter (fun s => s.1.2.eval (α^s.2) ≠ 0)
def SumOf (α : K) (S : Finset (Term K)) (B : ℝ) (x : K) :=
  ∃ (n : ℕ) (f : Fin n → Term K), (n:ℝ) ≤ B ∧ (∀ i, f i ∈ S) ∧ x = ∑ i, val α (f i)

theorem sumSmall {E : IntermediateField ℚ K} {A B : ℝ} {d x α : K} {S : Finset (Term K)}
    (ha : 0 ≤ A) (h : ∀ s ∈ S, Small E A (d*val α s)) (s : SumOf α S B x) :
    Small E (B*A) (d*x) := by
  obtain ⟨n,f,le,ok,rfl⟩ := s
  rw [Finset.mul_sum]
  have aux (t : Finset (Fin n)) :
      Small E (t.card*A) (∑ i ∈ t, d*val α (f i)) := by
    induction t using Finset.induction_on with
    | empty => simpa using (Small.zero (E:=E) (B:=0) le_rfl)
    | @insert i t hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (h _ (ok i)).add ih
  exact (aux univ).mono (mul_le_mul_of_nonneg_right (by simpa using le) ha)

theorem price (α : K) (R : Finset (Polynomial K × Polynomial K))
    (E : IntermediateField ℚ K) [NumberField E] (all : ∀ x : K, x ∈ E) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (N : Finset ℕ) (X : ℝ), 0 ≤ X →
      (∀ n ∈ N, 1 ≤ n ∧ (n:ℝ) ≤ X) →
      ∃ d : K, d ≠ 0 ∧ Small E (exp (N.card*X*A)) d ∧
        ∀ s ∈ legal α R N, Small E (exp (N.card*X*A)) (d*val α s) := by
  obtain ⟨S,hS⟩ := polys α (R.image Prod.fst ∪ R.image Prod.snd)
  obtain ⟨A,ha,h⟩ := hS E (fun x _ => all x)
  refine ⟨R.card*(A+A),by positivity,fun N X hx size => ?_⟩
  have one : ∀ s ∈ legal α R N, Fr E (X*(A+A)) (val α s) := by
    rintro ⟨p,n⟩ hs
    obtain ⟨hm,hz⟩ := mem_filter.mp hs
    obtain ⟨hp,hn⟩ := mem_product.mp hm
    obtain ⟨lo,hi⟩ := size n hn
    exact ((h p.1 (mem_union_left _ (mem_image_of_mem _ hp)) n lo).div
      (h p.2 (mem_union_right _ (mem_image_of_mem _ hp)) n lo) hz).mono
      (by rw [← mul_add]; gcongr)
  obtain ⟨d,hd,sd,ss⟩ := together _ _ one
  have le : exp ((legal α R N).card*(X*(A+A))) ≤ exp (N.card*X*(R.card*(A+A))) := by
    apply exp_le_exp.mpr
    have H := card_filter_le (R ×ˢ N) (fun s => s.1.2.eval (α^s.2) ≠ 0)
    rw [card_product] at H
    calc
      _ ≤ ((R.card*N.card:ℕ):ℝ)*(X*(A+A)) := mul_le_mul_of_nonneg_right (by exact_mod_cast H) (by positivity)
      _ = _ := by push_cast; ring
  exact ⟨d,hd,sd.mono le,fun s hs => (ss s hs).mono le⟩
theorem absorb (L Y M Z : ℝ) (r k : ℕ) (hl : 2 ≤ L) (hy : 1 ≤ Y)
    (hm : 1 ≤ M) (h : Z ≤ M*((k:ℝ)+1)^r) : Z ≤ exp ((M+r)*Y*L^k) := by
  have lp : 0 ≤ L := by linarith
  have mp : 0 ≤ M := by linarith
  have yl : 1 ≤ Y*L^k := one_le_mul_of_one_le_of_one_le hy (one_le_pow₀ (by linarith))
  have small : (k:ℝ)+1 ≤ L^k := by
    clear h yl
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  apply h.trans
  have m : M ≤ exp M := by linarith [add_one_le_exp M]
  have z : (k:ℝ)+1 ≤ exp k := add_one_le_exp _
  apply (mul_le_mul m (pow_le_pow_left₀ (by positivity) z r) (by positivity) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp,mul_assoc,add_mul]
  exact add_le_add (le_mul_of_one_le_right mp yl) (mul_le_mul_of_nonneg_left
    (by nlinarith [le_mul_of_one_le_left (pow_nonneg lp k) hy]) (by positivity))

variable [NumberField K]
theorem lemma43 (T : System K) (P : MvPolynomial (Fin (T.size 0)) K)
    (α : K) (R : Finset (Polynomial K × Polynomial K))
    (L c : ℝ) (hl : 2 ≤ L) (hc : 1 ≤ c)
    (Y : ℕ → ℝ) (hy : ∀ k, 1 ≤ Y k)
    (N : ℕ → Finset ℕ) (B : ℕ → ℝ)
    (count : ∀ k, ((N k).card:ℝ) ≤ c*Y k)
    (args : ∀ k n, n ∈ N k → 1 ≤ n ∧ (n:ℝ) ≤ c*L^k)
    (size : ∀ k, 1 ≤ B k ∧ (1+(T.size (k+1):ℝ))*B k ≤ exp (c*Y k*L^k))
    (off : ∀ k i, SumOf α (legal α R (N k)) (B k) (T.b k i))
    (mat : ∀ k i j, SumOf α (legal α R (N k)) (B k) (T.M k i j)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k, ∃ z : K, z ≠ 0 ∧ ∀ m,
      Small (⊤ : IntermediateField ℚ K)
        (exp (D*(1+P.totalDegree*∑ h ∈ range k, Y h*L^h)))
        (z*(T.push P k).coeff m) := by
  let E : IntermediateField ℚ K := ⊤
  have : FiniteDimensional ℚ E := by unfold E; infer_instance
  have : NumberField E := NumberField.mk
  have all : ∀ x : K, x ∈ E := fun _ => by simp [E]
  obtain ⟨A,ha,hA⟩ := price α R E all
  obtain ⟨S,n,ini⟩ := start P
  obtain ⟨d,hd,b,hb,w⟩ := ini E fun x _ => all x
  have bp := hb.1
  by_cases hu : P.totalDegree = 0
  · have eq (k : ℕ) : T.push P k = C (P.coeff 0) := by
      induction k with
      | zero => exact totalDegree_eq_zero_iff_eq_C.mp hu
      | succ k ih => rw [System.push,ih,aeval_C,algebraMap_eq]
    refine ⟨b,bp,fun k => ⟨d,hd,fun m => ?_⟩⟩
    rw [eq,hu,Nat.cast_zero,zero_mul,add_zero,mul_one]
    have s := w.coeffs 0
    rw [mul_comm,coeff_C_mul] at s
    by_cases h : m = 0
    · simpa [h] using s.mono (show b ≤ exp b by linarith [add_one_le_exp b])
    · simp [coeff_C,Ne.symm h]
      exact Small.zero (exp_pos _).le
  have cp : 0 ≤ c := by linarith
  have lp : 0 ≤ L := by linarith
  let W := c+c*c*A
  let D := b+n*W
  have wp : 0 ≤ W := by unfold W; positivity
  have dp : 0 ≤ D := by unfold D; positivity
  have le : n*W ≤ D*P.totalDegree := by
    have u : (1:ℝ) ≤ P.totalDegree := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu
    exact (le_add_of_nonneg_left bp).trans (le_mul_of_one_le_right dp u)
  let H (k : ℕ) := D*(1+P.totalDegree*∑ h ∈ range k, Y h*L^h)
  have iter (k : ℕ) : ∃ z : K, z ≠ 0 ∧ Words E n (exp (H k)) (T.push P k * C z) := by
    induction k with
    | zero =>
      refine ⟨d,hd,?_⟩
      rw [System.push]
      apply w.mono
      simp only [H,range_zero,sum_empty,mul_zero,add_zero,mul_one]
      have db : b ≤ D := le_add_of_nonneg_right (by positivity)
      linarith [add_one_le_exp D]
    | succ k ih =>
      obtain ⟨z,hz,g⟩ := ih
      have yp : 0 ≤ Y k := zero_le_one.trans (hy k)
      obtain ⟨e,he,se,ss⟩ := hA (N k) (c*L^k) (by positivity) (args k)
      let Rk := exp ((N k).card*(c*L^k)*A)
      have rp : 0 < Rk := exp_pos _
      have se' : Small E (B k*Rk) e := se.mono (le_mul_of_one_le_left rp.le (size k).1)
      refine ⟨z*e^n,mul_ne_zero hz (pow_ne_zero _ he),?_⟩
      have st := Words.step (T.M k) (T.b k) e se'
        (fun i => sumSmall rp.le ss (off k i)) (fun i j => sumSmall rp.le ss (mat k i j)) g
      rw [map_mul,aeval_C,MvPolynomial.algebraMap_eq,mul_assoc,← map_mul] at st
      rw [System.push]
      apply st.mono
      rw [Fintype.card_fin]
      have t : (1+(T.size (k+1):ℝ))*(B k*Rk) ≤ exp (W*(Y k*L^k)) := by
        rw [← mul_assoc]
        apply (mul_le_mul_of_nonneg_right (size k).2 rp.le).trans
        unfold Rk
        rw [← exp_add,exp_le_exp]
        have v := mul_le_mul_of_nonneg_right (count k) (show 0 ≤ c*L^k*A by positivity)
        unfold W
        linarith
      have bp' : 0 ≤ B k := zero_le_one.trans (size k).1
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t n) (exp_pos _).le).trans ?_
      rw [← Real.exp_nat_mul,← exp_add,exp_le_exp]
      have inc := mul_le_mul_of_nonneg_right le (show 0 ≤ Y k*L^k by positivity)
      simp only [H,sum_range_succ]
      linarith
  refine ⟨D,dp,fun k => ?_⟩
  obtain ⟨z,hz,g⟩ := iter k
  refine ⟨z,hz,fun m => ?_⟩
  have v := g.coeffs m
  rw [mul_comm,coeff_C_mul] at v
  exact v
end II208
