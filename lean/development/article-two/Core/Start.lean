import Core.Fraction
noncomputable section
namespace II109
open Finset Real II105 II108 MvPolynomial
open scoped NumberField Classical
variable {K I : Type} [Field K] [CharZero K] {E : IntermediateField ℚ K}
theorem Words.raise {n m : ℕ} {A : ℝ} {p : MvPolynomial I K}
    (h : Words E n A p) (le : n ≤ m) : Words E m A p := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.pad
theorem start (p : MvPolynomial I K) :
    ∃ (S : Finset K) (n : ℕ), ∀ (E : IntermediateField ℚ K) [NumberField E],
    (∀ x ∈ S, x ∈ E) → ∃ d : K, d ≠ 0 ∧ ∃ A : ℝ, Small E A d ∧ Words E n A (p*C d) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    refine ⟨{x},0,fun E _ h => ?_⟩
    obtain ⟨a,_,d,hd,b,c⟩ := scalarFr (h x (mem_singleton_self _))
    exact ⟨d,hd,_,b,by rw [← map_mul,mul_comm];exact Words.atom c⟩
  | mul_X p i ih =>
    obtain ⟨S,n,hs⟩ := ih
    refine ⟨S,n+1,fun E _ h => ?_⟩
    obtain ⟨d,a,B,b,c⟩ := hs E h
    exact ⟨d,a,B,b,by rw [mul_right_comm]; exact c.var i⟩
  | add p q hp hq =>
    obtain ⟨S,n,hs⟩ := hp
    obtain ⟨T,m,ht⟩ := hq
    refine ⟨S ∪ T,max n m,fun E _ h => ?_⟩
    obtain ⟨d,a,A,b,c⟩ := hs E fun x hx => h x (mem_union_left _ hx)
    obtain ⟨e,u,B,v,w⟩ := ht E fun x hx => h x (mem_union_right _ hx)
    refine ⟨d*e,mul_ne_zero a u,A*B+B*A,(b.mul v).mono (le_add_of_nonneg_right (v.mul b).1),?_⟩
    rw [add_mul,map_mul,← mul_assoc, mul_comm (C d) (C e),← mul_assoc]
    exact ((c.scale v).raise (le_max_left n m)).add ((w.scale b).raise (le_max_right n m))

theorem poly (β : K) (p : Polynomial K) :
    ∃ S : Finset K, ∀ (E : IntermediateField ℚ K) [NumberField E],
    (∀ x ∈ S, x ∈ E) → ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → Fr E (n*A) (p.eval (β^n)) := by
  induction p using Polynomial.induction_on' with
  | monomial m a =>
    refine ⟨{β,a},fun E _ h => ?_⟩
    obtain ⟨B,hb,b⟩ := scalarFr (h β (by simp))
    obtain ⟨D,hd,d⟩ := scalarFr (h a (by simp))
    refine ⟨D+m*B,by positivity,fun n hn => ?_⟩
    rw [Polynomial.eval_monomial]
    exact (d.mul ((b.pow n).pow m)).mono (by
      have l : (1:ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_right l hd])
  | add p q hp hq =>
    obtain ⟨S,hs⟩ := hp
    obtain ⟨T,ht⟩ := hq
    refine ⟨S ∪ T,fun E _ h => ?_⟩
    obtain ⟨A,a,b⟩ := hs E fun x hx => h x (mem_union_left _ hx)
    obtain ⟨B,c,d⟩ := ht E fun x hx => h x (mem_union_right _ hx)
    refine ⟨A+B+1,by positivity,fun n hn => ?_⟩
    rw [Polynomial.eval_add]
    exact ((b n hn).add (d n hn)).mono (by
      have l : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith)

theorem polys (β : K) (P : Finset (Polynomial K)) :
    ∃ S : Finset K, ∀ (E : IntermediateField ℚ K) [NumberField E],
    (∀ x ∈ S, x ∈ E) → ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ P, ∀ n : ℕ, 1 ≤ n → Fr E (n*A) (p.eval (β^n)) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨∅,fun _ _ _ => ⟨0,le_rfl,by simp⟩⟩
  | @insert p P _ ih =>
    obtain ⟨S,hs⟩ := poly β p
    obtain ⟨T,ht⟩ := ih
    refine ⟨S ∪ T,fun E _ h => ?_⟩
    obtain ⟨A,a,b⟩ := hs E fun x hx => h x (mem_union_left _ hx)
    obtain ⟨B,c,d⟩ := ht E fun x hx => h x (mem_union_right _ hx)
    refine ⟨A+B,by positivity,fun q hq n hn => ?_⟩
    rcases mem_insert.mp hq with rfl|hq
    · exact (b n hn).mono (by rw [mul_add];exact le_add_of_nonneg_right (by positivity))
    · exact (d q hq n hn).mono (by rw [mul_add];exact le_add_of_nonneg_left (by positivity))
