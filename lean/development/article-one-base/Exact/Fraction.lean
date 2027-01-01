import Exact.Uniform

/-! Complexity of a rational expression before evaluation. The same
representative controls the z-degrees and both specialized entries. -/
noncomputable section
namespace ArticleI
open Polynomial
open scoped Classical
variable {s u : Constants} {n m : ℕ} {f g : Series} {α : K}

def FractionBound (s : Constants) (α : K) (n : ℕ) (f : Series) :=
  ∃ N D : K[X], Represents f N D ∧ D.eval α ≠ 0 ∧ N.natDegree ≤ n ∧ D.natDegree ≤ n ∧
    Weight s n (N.eval α) ∧ Weight s n (D.eval α)

theorem fractionRaise (h : FractionBound s α n f) (sub : s ⊆ u) (le : n ≤ m) :
    FractionBound u α m f := by
  obtain ⟨N,D,r,e,a,b,c,d⟩ := h
  exact ⟨N,D,r,e,a.trans le,b.trans le,.raise (weightExtend sub c) le,
    .raise (weightExtend sub d) le⟩

theorem fractionZero : FractionBound s α n 0 :=
  ⟨0,1,by simp [Represents],by simp,by simp,by simp,by rw [eval_zero];exact .zero _,
    by rw [eval_one];exact .raise .one (Nat.zero_le _)⟩

theorem fractionSum (h : FractionBound s α n f) (k : FractionBound s α m g) :
    FractionBound s α (n+m+1) (f+g) := by
  obtain ⟨N,D,r,e,a,b,c,d⟩ := h
  obtain ⟨A,B,t,v,i,j,l,w⟩ := k
  refine ⟨N*B+D*A,D*B,⟨by rw [eval_mul];exact mul_ne_zero r.1 t.1,?_⟩,
    by rw [eval_mul];exact mul_ne_zero e v,?_,?_,?_,?_⟩
  · rw [coe_mul,coe_add,coe_mul,coe_mul,← r.2,← t.2];ring
  · exact natDegree_add_le _ _ |>.trans (max_le
      ((natDegree_mul_le.trans (Nat.add_le_add a j)).trans (Nat.le_succ _))
      ((natDegree_mul_le.trans (Nat.add_le_add b i)).trans (Nat.le_succ _)))
  · exact (natDegree_mul_le.trans (Nat.add_le_add b j)).trans (Nat.le_succ _)
  · rw [eval_add,eval_mul,eval_mul]
    exact weightAdd (.mul c w) (.mul d l)
  · rw [eval_mul];exact .raise (.mul d w) (Nat.le_succ _)

theorem fractionSmul {x : K} (a : Weight s m x) (h : FractionBound s α n f) :
    FractionBound s α (m+n) (x • f) := by
  obtain ⟨N,D,r,e,b,c,d,g⟩ := h
  refine ⟨C x*N,D,⟨r.1,?_⟩,e,?_,by omega,?_,.raise g (by omega)⟩
  · rw [PowerSeries.smul_eq_C_mul,coe_mul,coe_C,← r.2];ring
  · exact natDegree_mul_le.trans (Nat.add_le_add (by simp) b)
  · rw [eval_mul,eval_C];exact .mul a d

theorem fractionFinset {ι : Type} (t : Finset ι) (F : ι → Series)
    (h : ∀ i ∈ t, FractionBound s α n (F i)) :
    FractionBound s α (t.card*(n+1)) (∑ i ∈ t, F i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact fractionZero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
    exact fractionRaise (fractionSum (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) (by rfl) (by rw [Nat.add_mul];omega)

theorem polynomialCost (α : K) (P : K[X]) :
    ∃ (s : Constants) (k : ℕ), ∀ d : ℕ, 0 < d → Weight s (k*d) (P.eval (α^d)) := by
  induction P using Polynomial.induction_on' with
  | add P Q a b =>
    obtain ⟨s,k,h⟩ := a
    obtain ⟨u,l,g⟩ := b
    refine ⟨s ∪ u,k+l+1,fun d hd => ?_⟩
    rw [eval_add,Nat.add_mul,one_mul,Nat.add_mul]
    exact .raise (weightAdd (.raise (weightExtend Finset.subset_union_left (h d hd))
      (Nat.le_add_right _ (l*d))) (.raise (weightExtend Finset.subset_union_right (g d hd))
      (Nat.le_add_left _ _))) (by omega)
  | monomial n c =>
    refine ⟨{c,α},n+1,fun d hd => ?_⟩
    rw [eval_monomial,← pow_mul,Nat.add_mul,one_mul]
    exact .raise (.mul (.atom _ (by simp)) (weightPow (.atom _ (by simp)) (d*n)))
      (by rw [one_mul,mul_comm d];omega)

theorem fractionDilations (lt : ‖embed α‖ < 1) (hf : AllowedRHS f) :
    ∃ (s : Constants) (k : ℕ), ∀ d : ℕ, 0 < d → FractionBound s α (k*d) (V d f) := by
  obtain ⟨_,N,D,h,cy⟩ := hf
  obtain ⟨s,k,u⟩ := polynomialCost α N
  obtain ⟨v,l,w⟩ := polynomialCost α D
  refine ⟨s ∪ v,N.natDegree+D.natDegree+k+l,fun d hd =>
    ⟨_,_,composeRep h hd,?_,?_,?_,?_,?_⟩⟩
  · rw [eval_comp,eval_pow,eval_X]
    intro e
    have z : D.eval₂ embed (embed (α^d)) = 0 := by rw [← eval_map,eval_map_apply,e,map_zero]
    obtain ⟨m,hm,r⟩ := cy _ z
    have a := normUnity hm r
    rw [map_pow,norm_pow] at a
    exact (pow_lt_one₀ (norm_nonneg _) lt hd.ne').ne a
  · rw [natDegree_comp,natDegree_X_pow];exact Nat.mul_le_mul_right _ (by omega)
  · rw [natDegree_comp,natDegree_X_pow];exact Nat.mul_le_mul_right _ (by omega)
  · rw [eval_comp,eval_pow,eval_X]
    exact .raise (weightExtend Finset.subset_union_left (u d hd)) (Nat.mul_le_mul_right _ (by omega))
  · rw [eval_comp,eval_pow,eval_X]
    exact .raise (weightExtend Finset.subset_union_right (w d hd)) (Nat.mul_le_mul_right _ (by omega))
end ArticleI
