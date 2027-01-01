import Core.Start
noncomputable section
namespace II109
open Finset Real II105 II108
open scoped NumberField Classical
variable {K U : Type} [Field K] [CharZero K] {E : IntermediateField ℚ K} {T : Tower K U}
def entry (T : Tower K U) (k : ℕ) (i : Fin (T.size k)) (j : Option (Fin (T.size (k+1)))) :=
  j.elim (T.constants k i) (T.matrix k i)
theorem rows {β : K} (fmt : format T β) :
    ∃ (S : Finset K) (C L : ℝ) (r : ℕ), 1 ≤ C ∧ 1 ≤ L ∧
    (∀ k, (T.size k:ℝ) ≤ C*((k:ℝ)+1)^r ∧ 1+(T.size (k+1):ℝ) ≤ C*((k:ℝ)+1)^r) ∧
    ∀ (E : IntermediateField ℚ K) [NumberField E], (∀ x ∈ S, x ∈ E) →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k i j, Fr E (A*L^k) (entry T k i j) := by
  obtain ⟨P,R,c,r,M,L,hl,f⟩ := fmt
  obtain ⟨S,hS⟩ := polys β (P ∪ (R.image Prod.fst ∪ R.image Prod.snd))
  let C : ℝ := 1+c*2^r
  have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have size (k : ℕ) : (T.size k:ℝ) ≤ c*((k:ℝ)+1)^r := by exact_mod_cast (f k).1
  refine ⟨S,C,L,r,hc,by exact_mod_cast (show 1 ≤ L by omega),fun k => ⟨?_,?_⟩,fun E _ h => ?_⟩
  · exact (size k).trans (mul_le_mul_of_nonneg_right
      ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=r))).trans
      (le_add_of_nonneg_left zero_le_one)) (by positivity))
  · have u : (k:ℝ)+1+1 ≤ 2*(k+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have v := size (k+1)
    rw [Nat.cast_succ] at v
    have w := v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u r) (by positivity))
    rw [mul_pow] at w
    unfold C
    nlinarith [one_le_pow₀ (show (1:ℝ) ≤ k+1 by simp) (n:=r)]
  · obtain ⟨A,a,b⟩ := hS E h
    refine ⟨M*(A+A),by positivity,fun k i j => ?_⟩
    obtain ⟨n,hn,le,⟨p,hp,hz,eq⟩,hm⟩ := (f k).2 i
    have l : (n:ℝ) ≤ M*(L:ℝ)^k := by exact_mod_cast le
    have z := mul_le_mul_of_nonneg_right l (add_nonneg a a)
    cases j with
    | none =>
      change Fr _ _ (T.constants k i)
      rw [eq]
      exact ((b p.1 (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hp))) n hn).div
        (b p.2 (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hp))) n hn) hz).mono
        (by linarith)
    | some j =>
      obtain ⟨p,hp,eq⟩ := hm j
      change Fr _ _ (T.matrix k i j)
      rw [eq]
      exact (b p (mem_union_left _ hp) n hn).mono (by linarith [show 0 ≤ (n:ℝ)*A by positivity])

theorem common (k : ℕ) {A C X Y : ℝ} (hc : 1 ≤ C) (hx : 1 ≤ X) (hy : 1 ≤ Y) (ha : 0 ≤ A)
    (size : (T.size k:ℝ) ≤ C*X ∧ 1+(T.size (k+1):ℝ) ≤ C*X)
    (h : ∀ i j, Fr E (A*Y) (entry T k i j)) :
    ∃ d : K, d ≠ 0 ∧ ∃ B : ℝ, Small E B d ∧ (∀ i, Small E B (d*T.constants k i)) ∧
    (∀ i j, Small E B (d*T.matrix k i j)) ∧
    (1+(T.size (k+1):ℝ))*B ≤ exp ((C+C*C*A)*(X*X)*Y) := by
  let J := Fin (T.size k) × Option (Fin (T.size (k+1)))
  obtain ⟨d,a,b,c⟩ := together (E:=E) (A:=A*Y) (univ : Finset J)
    (fun z => entry T k z.1 z.2) (fun z _ => h _ _)
  refine ⟨d,a,_,b,fun i => c (i,none) (mem_univ _),fun i j => c (i,some j) (mem_univ _),?_⟩
  have cp : 0 ≤ C := by linarith
  have xp : 0 ≤ X := by linarith
  have yp : 0 ≤ Y := by linarith
  have l : ((univ : Finset J).card:ℝ) ≤ C*X*(C*X) := by
    simp only [J,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Nat.cast_mul,
      Nat.cast_add,Nat.cast_one]
    exact mul_le_mul size.1 (by rw [add_comm];exact size.2) (by positivity) (by positivity)
  have m : C*X ≤ C*X*X*Y := (le_mul_of_one_le_right (by positivity) hx).trans
    (le_mul_of_one_le_right (by positivity) hy)
  refine (mul_le_mul_of_nonneg_right (size.2.trans (show C*X ≤ exp (C*X) by
    linarith [add_one_le_exp (C*X)])) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ A*Y by positivity)]
