import ArticleOne.BReduction
noncomputable section
namespace I6B.Elim
open ArticleI
open scoped Classical
variable {A : Type} [CommRing A] [Algebra K A]
variable {a m k r l d H : ℕ}

def toMon (w : Fin m → ℕ) (h : wt w ≤ l) : Mon m l :=
  ⟨Finsupp.optionElim (l-wt w) (Finsupp.equivFunOnFinite.symm w), by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_,Finset.subset_univ _⟩
    rw [Fintype.sum_option]
    simp only [Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some]
    exact Nat.sub_add_cancel h⟩

theorem toMon_apply (w : Fin m → ℕ) (h : wt w ≤ l) (i : Fin m) :
    expVec (toMon w h) i = w i := by
  simp [toMon,expVec]

def rowTerm (V : Vars A a (R r k) k) (p : Row a r k d H) :=
  V.term ⟨p.1.val,fun i => (p.2.2.1 i).val,fun i => expVec p.2.2.2 i,fun i => (p.2.1 i).val⟩

theorem rows (V : Vars A a (R r k) k) :
    reduced V (2*H) (k*ell r k d*d) (ell r k d) d ≤
      Submodule.span K (Set.range (rowTerm (r := r) (d := d) (H := H) V)) := by
  apply Submodule.span_mono
  rintro _ ⟨s,⟨z,y,w,_⟩,lo,rfl⟩
  have bound (i : Fin a) : s.y i < k*ell r k d*d+1 := Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := s.y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)).trans y)
  let p : Row a r k d H := (⟨s.z,by omega⟩,fun i => ⟨s.u i,lo i⟩,
    fun i => ⟨s.y i,bound i⟩,toMon s.w (by omega))
  refine ⟨p,?_⟩
  simp only [rowTerm,p,toMon_apply]

theorem box_prod {V : Vars A a m k} {ι : Type} (f : ι → A) (s : Finset ι)
    (w : ι → ℕ) (h : ∀ i, f i ∈ box V 0 0 1 1) :
    ∏ i ∈ s, f i ^ w i ∈ box V 0 0 (∑ i ∈ s, w i) (∑ i ∈ s, w i) := by
  have one : (1 : A) ∈ box V 0 0 0 0 := by
    apply Submodule.subset_span
    exact ⟨⟨0,0,0,0⟩,by simp [Fits,wt],by simp [Vars.term]⟩
  have powers (i : ι) (n : ℕ) : f i^n ∈ box V 0 0 n n := by
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ]; simpa only [zero_add] using box_mul ih (h i)
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    simpa only [zero_add] using box_mul (powers i (w i)) ih

theorem column_box (V : Vars A a m k) (X : Fin r → A) (hx : ∀ i, X i ∈ box V 0 0 1 1)
    (p : Fin (H+1) × Mon r l) :
    V.z^p.1.val * (∏ i, X i ^ expVec p.2 i) ∈ box V H 0 l l := by
  have hz : V.z^p.1.val ∈ box V H 0 0 0 := by
    apply Submodule.subset_span
    exact ⟨⟨p.1.val,0,0,0⟩,by simp [Fits,wt,Nat.le_of_lt_succ p.1.isLt],by simp [Vars.term]⟩
  have le : (∑ i, expVec p.2 i) ≤ l := by
    have E := exp_sum p.2
    change p.2.val none + (expVec p.2).sum (fun _ x => x) = l at E
    rw [Finsupp.sum_fintype _ _ (by simp)] at E
    omega
  have mem := box_mul hz (box_prod X Finset.univ (fun i => expVec p.2 i) hx)
  apply Submodule.span_mono _ mem
  rintro _ ⟨s,h,rfl⟩
  refine ⟨s,?_,rfl⟩
  unfold Fits at *
  omega
end I6B.Elim
