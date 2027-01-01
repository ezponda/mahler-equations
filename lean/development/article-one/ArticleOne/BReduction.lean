import ArticleOne.BColumns
noncomputable section
namespace I6B.Elim
open ArticleI
variable {A : Type} [CommRing A] [Algebra K A]
variable {a m k : ℕ}

structure Vars (A : Type) (a m k : ℕ) where
  z : A
  y : Fin a → A
  w : Fin m → A
  u : Fin k → A

structure Exps (a m k : ℕ) where
  z : ℕ
  y : Fin a → ℕ
  w : Fin m → ℕ
  u : Fin k → ℕ

def wt {n : ℕ} (f : Fin n → ℕ) := ∑ i, f i

def Vars.term (V : Vars A a m k) (s : Exps a m k) :=
  V.z^s.z * (∏ i, V.y i ^ s.y i) * (∏ i, V.w i ^ s.w i) * ∏ i, V.u i ^ s.u i

def Exps.plus (s t : Exps a m k) : Exps a m k :=
  ⟨s.z+t.z,s.y+t.y,s.w+t.w,s.u+t.u⟩

omit [Algebra K A] in
theorem term_mul (V : Vars A a m k) (s t : Exps a m k) :
    V.term (s.plus t) = V.term s * V.term t := by
  simp only [Vars.term,Exps.plus,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  ring

theorem wt_add {n : ℕ} (f g : Fin n → ℕ) : wt (f+g) = wt f + wt g := by
  simp [wt,Finset.sum_add_distrib]

def Fits (h D l t : ℕ) (s : Exps a m k) :=
  s.z ≤ h ∧ wt s.y ≤ D ∧ wt s.w + wt s.u ≤ l ∧ wt s.u ≤ t

def box (V : Vars A a m k) (h D l t : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ s, Fits h D l t s ∧ V.term s = x}

def reduced (V : Vars A a m k) (h D l d : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ s, Fits h D l l s ∧ (∀ i, s.u i < d) ∧ V.term s = x}

variable {V : Vars A a m k} {h D l t d : ℕ} {x y : A}

theorem box_ind {W : Submodule K A} (p : x ∈ box V h D l t)
    (H : ∀ s, Fits h D l t s → y * V.term s ∈ W) : y*x ∈ W := by
  induction p using Submodule.span_induction with
  | mem x hx => obtain ⟨s,hs,rfl⟩ := hx; exact H s hs
  | zero => rw [mul_zero]; exact W.zero_mem
  | add _ _ _ _ a b => rw [mul_add]; exact W.add_mem a b
  | smul c _ _ a => rw [mul_smul_comm]; exact W.smul_mem c a

theorem box_mul {h' D' l' t' : ℕ} (p : x ∈ box V h D l t) (q : y ∈ box V h' D' l' t') :
    x*y ∈ box V (h+h') (D+D') (l+l') (t+t') := by
  apply box_ind q
  intro s hs
  rw [mul_comm]
  apply box_ind p
  intro r hr
  apply Submodule.subset_span
  refine ⟨s.plus r,?_,term_mul _ _ _⟩
  simp only [Fits,Exps.plus,wt_add] at *
  omega

theorem coeff_pow (p : x ∈ box V h D 0 0) (n : ℕ) :
    x^n ∈ box V (n*h) (n*D) 0 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply Submodule.subset_span
    exact ⟨⟨0,0,0,0⟩,by simp [Fits,wt],by simp [Vars.term]⟩
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul]
    simpa only [add_zero] using box_mul ih p

set_option maxHeartbeats 800000 in
theorem reduce (V : Vars A a m k) (C : A) (hc : C ∈ box V h D 0 0)
    (hd : 0 < d) (rel : ∀ i, C * (V.u i)^d ∈ box V h D d (d-1))
    (l n : ℕ) (s : Exps a m k)
    (p : Fits s.z (wt s.y) l n s) :
    C^n * V.term s ∈ reduced V (s.z+n*h) (wt s.y+n*D) l d := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero,one_mul]
    apply Submodule.subset_span
    refine ⟨s,?_,?_,rfl⟩
    · simp [Fits] at p ⊢; omega
    intro i
    have le : s.u i ≤ wt s.u := Finset.single_le_sum (f := s.u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    unfold Fits at p
    omega
  | succ n ih =>
    by_cases small : ∀ i, s.u i < d
    · rw [pow_succ, mul_assoc]
      have step := box_mul (coeff_pow hc n) hc
      rw [← mul_assoc,mul_comm (C^n*C) (V.term s)]
      apply box_ind step
      intro r hr
      apply Submodule.subset_span
      refine ⟨s.plus r,?_,?_,term_mul _ _ _⟩
      · simp only [Fits,Exps.plus,wt_add,Nat.succ_mul] at *; omega
      intro i
      have le : r.u i ≤ wt r.u := Finset.single_le_sum (f := r.u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      change s.u i + r.u i < d
      have := small i
      unfold Fits at hr
      omega
    push Not at small
    obtain ⟨i,hi⟩ := small
    let r : Exps a m k := ⟨s.z,s.y,s.w,Function.update s.u i (s.u i-d)⟩
    have U : s.u = r.u + Pi.single i d := by
      funext j
      by_cases e : j = i
      · subst j; simp [r,Nat.sub_add_cancel hi]
      simp [r,e]
    have w : wt s.u = wt r.u + d := by
      rw [U,wt_add]; simp [wt,Pi.single_apply]
    have E : V.term s = V.term r * V.u i ^ d := by
      unfold Vars.term
      rw [U]
      simp only [Pi.add_apply,pow_add,Finset.prod_mul_distrib]
      rw [show (∏ j, V.u j ^ ((Pi.single i d : Fin k → ℕ) j)) = V.u i ^ d from by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ ne; simp [ne]
        simp]
      rw [← mul_assoc]
    rw [E,pow_succ,show C^n*C*(V.term r*V.u i^d) = (C^n*V.term r)*(C*V.u i^d) by ring]
    apply box_ind (rel i)
    intro b hb
    rw [mul_assoc,← term_mul]
    have fit : Fits (r.plus b).z (wt (r.plus b).y) l n (r.plus b) := by
      simp only [Fits,Exps.plus,wt_add] at *
      have : wt r.w = wt s.w := rfl; omega
    have res := ih (r.plus b) fit
    apply Submodule.span_mono _ res
    rintro _ ⟨t,ht,lo,rfl⟩
    refine ⟨t,?_,lo,rfl⟩
    simp only [Fits,Exps.plus,wt_add,Nat.succ_mul] at *
    have : r.z = s.z := rfl
    have : wt r.y = wt s.y := rfl
    omega
end I6B.Elim
