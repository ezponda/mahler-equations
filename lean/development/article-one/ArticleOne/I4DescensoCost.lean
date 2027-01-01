import ArticleOne.I4DescensoPrinted
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset PowerSeries
open scoped Classical
noncomputable section

def Cost (d B : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, (z:ℚ) = d*x ∧ z.natAbs ≤ B

variable {d e B C X : ℕ} {x y : ℚ}

theorem Cost.zero (d B : ℕ) : Cost d B 0 := ⟨0,by simp,by simp⟩
theorem Cost.int (z : ℤ) (b : z.natAbs ≤ B) : Cost 1 B z := ⟨z,by simp,b⟩
theorem Cost.weaken (h : Cost d B x) (le : B ≤ C) : Cost d C x := by
  obtain ⟨z,hz,b⟩ := h
  exact ⟨z,hz,b.trans le⟩
theorem Cost.mul (h : Cost d B x) (g : Cost e C y) : Cost (d*e) (B*C) (x*y) := by
  obtain ⟨a,ha,ba⟩ := h
  obtain ⟨b,hb,bb⟩ := g
  exact ⟨a*b,by rw [Int.cast_mul,ha,hb,Nat.cast_mul]; ring,
    by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ba bb⟩
theorem Cost.sum {ι : Type} (s : Finset ι) (v : ι → ℚ)
    (h : ∀ i ∈ s, Cost d B (v i)) : Cost d (s.card*B) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _ _
  | @insert i s hi ih =>
    obtain ⟨a,ha,ba⟩ := h i (mem_insert_self _ _)
    obtain ⟨b,hb,bb⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact ⟨a+b,by rw [Int.cast_add,ha,hb,mul_add],
      (Int.natAbs_add_le _ _).trans (by omega)⟩

def Through (X d B : ℕ) (Y : PS) := ∀ n ≤ X, Cost d B (coeff n Y)
variable {Y Z : PS}

theorem Through.mul (h : Through X d B Y) (g : Through X e C Z) :
    Through X (d*e) ((X+1)*(B*C)) (Y*Z) := by
  intro n hn
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Cost.weaken (Cost.sum _ _ (B := B*C) ?_) (by rw [card_range]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hn))
  intro j hj
  exact (h j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hn)).mul
    (g _ ((Nat.sub_le n j).trans hn))

theorem Through.one (X : ℕ) : Through X 1 1 1 := by
  intro n _
  by_cases z : n = 0
  · subst n; simp; exact ⟨1,by simp,by simp⟩
  rw [coeff_one,ite_eq_right z]
  exact .zero _ _

theorem Through.prod {ι : Type} (s : Finset ι) (v : ι → PS)
    (h : ∀ i ∈ s, Through X d B (v i)) :
    Through X (d^s.card) (((X+1)*B)^s.card) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Through.one X
  | @insert i s hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ',pow_succ',mul_assoc]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Through.pad {n D : ℕ} (h : Through X (d^n) (B^n) Y)
    (le : n ≤ D) (db : d ≤ B) : Through X (d^D) (B^D) Y := by
  intro j hj
  obtain ⟨z,eq,cap⟩ := h j hj
  have b := Nat.mul_le_mul (Nat.pow_le_pow_left db (D-n)) cap
  rw [← pow_add,Nat.sub_add_cancel le] at b
  refine ⟨(d:ℤ)^(D-n)*z,?_,by simpa [Int.natAbs_mul] using b⟩
  rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,eq,← mul_assoc,← Nat.cast_pow,← Nat.cast_mul,
    ← pow_add,Nat.sub_add_cancel le]
end
end I4Descenso
