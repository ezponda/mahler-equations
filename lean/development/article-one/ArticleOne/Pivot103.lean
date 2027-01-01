import ArticleOne.I4ContactoAngleRegular
open Matrix Finset I4Contacto.Angles
open scoped Classical
namespace Pivot103

/-- Arithmetic data on entries only. The rows and columns are independent lists.
At a prime p one can take u=p^v, q=p^g with v the pivot order. -/
def Pivots {ι : Type} (A : Matrix ι ι ℤ) : Prop :=
  ∀ (n : ℕ) (r c : Fin (n+1) → ι), Function.Injective r → Function.Injective c →
    ∃ (i j : Fin (n+1)) (u q h : ℤ) (B : ℕ),
      u ≠ 0 ∧ A (r i) (c j) = u*h ∧ IsCoprime q h ∧
      (∀ k, k ≠ j → u*q ∣ A (r i) (c k)) ∧
      (∀ a b : Fin n, (A (r (i.succAbove a)) (c (j.succAbove b))).natAbs ≤ B) ∧
      Fintype.card (Equiv.Perm (Fin n))*B^n < q.natAbs

lemma minors {ι : Type} (A : Matrix ι ι ℤ) (hp : Pivots A)
    (n : ℕ) (r c : Fin n → ι) (hr : Function.Injective r) (hc : Function.Injective c) :
    (A.submatrix r c).det ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i,j,u,q,h,B,hu,pivot,unit,other,size,cap⟩ := hp n r c hr hc
    let T := A.submatrix r c
    let L (k : Fin (n+1)) := T.submatrix i.succAbove k.succAbove
    have ne : (L j).det ≠ 0 :=
      ih (r ∘ i.succAbove) (c ∘ j.succAbove)
        (hr.comp Fin.succAbove_right_injective) (hc.comp Fin.succAbove_right_injective)
    have small : (L j).det.natAbs < q.natAbs := by
      have hh := detCap (L j) (C:=B) size
      rw [Fintype.card_fin] at hh
      exact hh.trans_lt cap
    let f (k : Fin (n+1)) := (-1:ℤ)^((i:ℕ)+(k:ℕ)) * T i k * (L k).det
    intro z
    have sum : ∑ k, f k = 0 := (det_succ_row T i).symm.trans z
    have ds : u*q ∣ ∑ k ∈ univ.erase j, f k := by
      apply Finset.dvd_sum
      intro k hk
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (other k (mem_erase.mp hk).1) _) _
    rw [← add_sum_erase univ f (mem_univ j)] at sum
    have d : u*q ∣ f j := by rw [eq_neg_of_add_eq_zero_left sum]; exact dvd_neg.mpr ds
    let t := (-1:ℤ)^((i:ℕ)+(j:ℕ)) * (L j).det
    have dt : u*q ∣ u*(h*t) := by
      have e : f j = u*(h*t) := by
        change (-1:ℤ)^_ * A (r i) (c j) * (L j).det = _
        rw [pivot]
        unfold t
        ring
      exact e ▸ d
    have dqt : q ∣ t := unit.dvd_of_dvd_mul_left (mul_dvd_mul_iff_left hu |>.mp dt)
    have te : t.natAbs = (L j).det.natAbs := by simp [t,Int.natAbs_mul,Int.natAbs_pow]
    have dp : q.natAbs ∣ (L j).det.natAbs := te ▸ Int.natAbs_dvd_natAbs.mpr dqt
    exact small.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ne) dp)

theorem nonsingular {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (hp : Pivots A) : A.det ≠ 0 := by
  let e := (Fintype.equivFin ι).symm
  have h := minors A hp _ e e e.injective e.injective
  rwa [det_submatrix_equiv_self] at h

/-- W is the row-cleared matrix. v is the final column scale. -/
def Certificate {ι : Type} (A : Matrix ι ι ℤ) : Prop :=
  ∃ (W : Matrix ι ι ℤ) (u v : ι → ℤ),
    (∀ i j, v j * W i j = u i * A i j) ∧ (∀ j, v j ≠ 0) ∧ Pivots W

theorem certified {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (cert : Certificate A) : A.det ≠ 0 := by
  obtain ⟨W,u,v,h,nz,hp⟩ := cert
  have he : (∏ i, v i) * W.det = (∏ i, u i) * A.det := by
    rw [← det_mul_row, ← det_mul_column]
    congr 1
    ext i j
    exact h i j
  intro z
  rw [z,mul_zero] at he
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => nz i)) (nonsingular _ hp) he

theorem regular {ι σ : Type} (I : Finset ι) (J : Finset σ) (D : σ → ι → ℕ)
    (C R H : ℕ) (B : ℝ) (pc : 0 < C) (pr : 0 < R)
    (d : ∀ j ∈ J, ∀ i ∈ I, D j i ≤ R)
    (big : Fintype.card (Equiv.Perm (Option ↥I))*(C*R)^Fintype.card (Option ↥I) ≤ H)
    (cap : ((Fintype.card (Equiv.Perm (Option ↥I))*(C*R)^Fintype.card (Option ↥I) : ℕ):ℝ) ≤ B)
    (cert : ∀ (e : Option ↥I ↪ ↥J) (A : Matrix (Option ↥I) (Option ↥I) ℤ),
      (∀ i, rayRow I D C (e i).val (A i)) → Certificate A) :
    regularRows J I (rayRow I D C) H B := by
  intro e A row
  have size (i j) : (A i j).natAbs ≤ C*R := by
    obtain ⟨c,h,h0,h1⟩ := row i
    cases j with
    | none =>
      rw [h0]
      exact (h none).2.trans (Nat.le_mul_of_pos_right _ pr)
    | some j =>
      rw [h1, Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul (h _).2 (d _ (e i).property _ j.property)
  refine ⟨certified A (cert e A row),(detCap A size).trans big,?_⟩
  intro i
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact (Nat.cast_le.mpr (adjCap A (Nat.mul_pos pc pr) size _ _)).trans cap

/-- Only sizes of entries and their prime orders. No divisibility of minors
or assertion about the determinant is among the hypotheses. -/
def Wide {ι : Type} (A : Matrix ι ι ℤ) : Prop :=
  ∀ (n : ℕ) (r c : Fin (n+1) → ι), Function.Injective r → Function.Injective c →
    ∃ (i j : Fin (n+1)) (p g B : ℕ),
      Nat.Prime p ∧ A (r i) (c j) ≠ 0 ∧
      (∀ k, k ≠ j → A (r i) (c k) ≠ 0 ∧
        (A (r i) (c j)).natAbs.factorization p + g ≤ (A (r i) (c k)).natAbs.factorization p) ∧
      (∀ a b : Fin n, (A (r (i.succAbove a)) (c (j.succAbove b))).natAbs ≤ B) ∧
      Fintype.card (Equiv.Perm (Fin n))*B^n < p^g

theorem ofWide {ι : Type} {A : Matrix ι ι ℤ} (w : Wide A) : Pivots A := by
  intro n r c hr hc
  obtain ⟨i,j,p,g,B,pp,nz,others,sz,cap⟩ := w n r c hr hc
  let x := A (r i) (c j)
  let v := x.natAbs.factorization p
  have xn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr nz
  have dvd : ((p^v:ℕ):ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.ordProj_dvd _ _)
  obtain ⟨h,hh⟩ := dvd
  have unit : IsCoprime (p:ℤ) h := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change (p:ℤ).natAbs.gcd h.natAbs = 1
    rw [Int.natAbs_natCast]
    apply pp.coprime_iff_not_dvd.mpr
    intro d
    have d' : p^(v+1) ∣ x.natAbs := by
      conv_rhs => rw [hh,Int.natAbs_mul,Int.natAbs_natCast]
      rw [pow_succ]
      exact Nat.mul_dvd_mul_left _ d
    exact (Nat.not_succ_le_self v) ((pp.pow_dvd_iff_le_factorization xn).mp d')
  refine ⟨i,j,↑(p^v),↑(p^g),h,B,Int.natCast_ne_zero.mpr (pow_ne_zero _ pp.ne_zero),hh,
    ?_,?_,sz,?_⟩
  · rw [Nat.cast_pow]
    exact unit.pow_left
  · intro k hk
    obtain ⟨ne,le⟩ := others k hk
    rw [← Nat.cast_mul,← pow_add,Int.natCast_dvd]
    exact (pp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ne)).mpr le
  · rwa [Int.natAbs_natCast]

end Pivot103

namespace Pivot103
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def cleared (c d : Matrix ι ι ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => c i j * ∏ k ∈ univ.erase j, d i k

theorem clearCertificate (A c D d : Matrix ι ι ℤ) (v : ι → ℤ)
    (fact : ∀ i j, A i j = c i j * D i j)
    (complement : ∀ i j, v j = D i j * d i j)
    (nv : ∀ j, v j ≠ 0) (wide : Wide (cleared c d)) : Certificate A := by
  refine ⟨cleared c d,fun i => ∏ k, d i k,v,?_,nv,ofWide wide⟩
  intro i j
  change v j * (c i j * ∏ k ∈ univ.erase j, d i k) = (∏ k, d i k) * A i j
  rw [complement i j,fact i j,← mul_prod_erase univ (d i) (mem_univ j)]
  ring

def extD {α σ : Type} (I : Finset α) (D : σ → α → ℕ) (j : σ) : Option ↥I → ℤ
  | none => 1
  | some i => D j i

theorem regularOfWide {α σ : Type} (I : Finset α) (J : Finset σ) (D : σ → α → ℕ)
    (C R H : ℕ) (B : ℝ) (pc : 0 < C) (pr : 0 < R)
    (size : ∀ j ∈ J, ∀ i ∈ I, D j i ≤ R)
    (big : Fintype.card (Equiv.Perm (Option ↥I))*(C*R)^Fintype.card (Option ↥I) ≤ H)
    (cap : ((Fintype.card (Equiv.Perm (Option ↥I))*(C*R)^Fintype.card (Option ↥I) : ℕ):ℝ) ≤ B)
    (v : Option ↥I → ℤ) (d : σ → Option ↥I → ℤ)
    (nv : ∀ j, v j ≠ 0)
    (div : ∀ j ∈ J, ∀ k, v k = extD I D j k * d j k)
    (sep : ∀ (e : Option ↥I ↪ ↥J) (c : Matrix (Option ↥I) (Option ↥I) ℤ),
      (∀ i j, c i j ≠ 0 ∧ (c i j).natAbs ≤ C) →
      Wide (cleared c (Matrix.of fun i j => d (e i).val j))) :
    regularRows J I (rayRow I D C) H B := by
  apply regular I J D C R H B pc pr size big cap
  intro e A row
  unfold rayRow at row
  choose c bounds h0 h1 using row
  refine clearCertificate A (Matrix.of c) (Matrix.of fun i j => extD I D (e i).val j)
    (Matrix.of fun i j => d (e i).val j) v ?_ (fun i j => div _ (e i).property j)
    nv (sep e (Matrix.of c) bounds)
  intro i j
  cases j with
  | none => simpa [extD] using h0 i
  | some j => exact h1 i j

end Pivot103
