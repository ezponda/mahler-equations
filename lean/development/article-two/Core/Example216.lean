import Core.Test216
import Core.Examples177
import Core.LevelPole175
import Core.Window174
noncomputable section
namespace II216
open II106 II174 II175 Polynomial
variable {k I : Type} [Field k] {l q : ℕ} {G : I → Type}

private theorem lower {ι : Type} (x : kˣ) (L : ℚ)
    (s : Finset ι) (f : ι → RatFunc k) (h : ∀ i ∈ s, L < ord (f i) x)
    (neg : L < 0) : L < ord (∑ i ∈ s, f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,ordZero]; exact neg
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    by_cases hz : f a + ∑ i ∈ s, f i = 0
    · rw [hz,ordZero]; exact neg
    exact lt_of_lt_of_le (lt_min (h a (by simp))
      (ih fun i hi => h i (by simp [hi]))) (sumLe hz)

private theorem simple {P : Polynomial k} {x : k} (h : P.IsRoot x)
    (d : ¬ (derivative P).IsRoot x) : P.rootMultiplicity x = 1 := by
  have n : P ≠ 0 := by intro e; simp [e] at d
  have pos := (rootMultiplicity_pos n).mpr h
  by_contra bad
  exact d (isRoot_iterate_derivative_of_lt_rootMultiplicity
    (show 1 < P.rootMultiplicity x by omega))

private theorem comboOrd (k : Type) [Field k] (t : Data l q I G) (i : I)
    (p : ∀ g, red k (t.p i g) = X) (a : ∀ g, t.a i g = 1)
    (b : Function.Injective (t.b i)) (s : Finset (G i)) (r : G i → k)
    (nz : ∃ g ∈ s, r g ≠ 0) : (∃ e : ℕ, 0 < e ∧ ord (Combo k t i s r) 1 = -(e:ℚ)) ∧
    ∀ x : kˣ, x ≠ 1 → 0 ≤ ord (Combo k t i s r) x := by
  classical
  let f (g : G i) := rf (C (r g) * X) / rf ((1-X : Polynomial k)^(t.b i g))
  have eq : Combo k t i s r = ∑ g ∈ s, f g := by simp [Combo,f,p,a]
  have den : (1-X : Polynomial k) ≠ 0 := by
    intro h
    have := congrArg (eval (0:k)) h
    simp at this
  have term (x : kˣ) (g : G i) (h : r g ≠ 0) :
      ord (f g) x = -((t.b i g : ℚ) * (1-X : Polynomial k).rootMultiplicity (x:k)) := by
    have ne := mul_ne_zero (show C (r g) ≠ 0 by simp [h]) (X_ne_zero (R:=k))
    have no : ¬ (C (r g)*X).IsRoot (x:k) := by simp [IsRoot,h]
    unfold f
    change ord (embed k _ / embed k _) _ = _
    rw [ord_frac _ _ ne (pow_ne_zero _ den),rootMultiplicity_eq_zero no,root_pow _ den]
    simp
  have zero (x : kˣ) (g : G i) (h : r g = 0) : ord (f g) x = 0 := by
    have e : f g = 0 := by simp [f,rf,h]
    rw [e,ordZero]
  rw [eq]
  constructor
  · have one : (1-X : Polynomial k).rootMultiplicity 1 = 1 :=
      simple (by simp [IsRoot]) (by simp [IsRoot])
    obtain ⟨g,hg,maxi⟩ := Finset.exists_max_image (s.filter (fun g => r g ≠ 0)) (t.b i)
      (by obtain ⟨u,hu,nu⟩ := nz; exact ⟨u,Finset.mem_filter.mpr ⟨hu,nu⟩⟩)
    obtain ⟨gs,gn⟩ := Finset.mem_filter.mp hg
    have pos := ((t.ok i).2.2.2.2 g).2.2.2
    have neg : -(t.b i g : ℚ) < 0 := by simp [pos]
    have at1 (j : G i) (h : r j ≠ 0) : ord (f j) 1 = -(t.b i j:ℚ) := by
      simpa [one] using term 1 j h
    refine ⟨_,pos,?_⟩
    rw [← Finset.add_sum_erase s f gs,domAdd (show ord (f g) 1 < 0 by rw [at1 g gn]; exact neg),at1 g gn]
    rw [at1 g gn]
    apply lower _ _ _ _ ?_ neg
    intro j hj
    obtain ⟨jne,js⟩ := Finset.mem_erase.mp hj
    by_cases jn : r j = 0
    · rw [zero _ _ jn]; exact neg
    rw [at1 j jn,neg_lt_neg_iff]
    exact_mod_cast lt_of_le_of_ne (maxi j (Finset.mem_filter.mpr ⟨js,jn⟩)) (b.ne jne)
  · intro x hx
    have no : ¬ (1-X : Polynomial k).IsRoot (x:k) := by
      rw [IsRoot,eval_sub,eval_one,eval_X,sub_eq_zero]
      exact fun e => hx (Units.ext e.symm)
    have reg (j : G i) : 0 ≤ ord (f j) x := by
      by_cases n : r j = 0
      · rw [zero _ _ n]
      rw [term x j n,rootMultiplicity_eq_zero no]; simp
    suffices ∀ u : Finset (G i), 0 ≤ ord (∑ j ∈ u, f j) x from this s
    intro u
    induction u using Finset.induction_on with
    | empty => rw [Finset.sum_empty,ordZero]
    | @insert j u h ih => rw [Finset.sum_insert h]; exact regAdd (reg _) ih

private theorem generalH3 (k : Type) [Field k] (t : Data l q I G) (i : I)
    (p : ∀ g, red k (t.p i g) = X) (a : ∀ g, t.a i g = 1)
    (b : Function.Injective (t.b i)) (unit : (red k (t.B i)).eval 1 ≠ 0)
    (above : ∀ j, 1 < j → ∀ y : kˣ, Level q j y → (red k (t.B i)).eval (y:k) ≠ 0)
    (point : ∀ e : ℕ, 0 < e → ∃ y : kˣ, Level q 1 y ∧ (red k (t.A i)).eval (y:k) ≠ 0 ∧
        (l:ℚ) * (red k (t.B i)).rootMultiplicity (y:k) ≠ ((l:ℚ)-1)*e) :
    H3 k t i := by
  refine ⟨unit,0,above,?_⟩
  intro s r nz
  obtain ⟨⟨e,he,h⟩,reg⟩ := comboOrd k t i p a b s r nz
  refine ⟨⟨1,levelOne _,?_⟩,?_,?_⟩
  · rw [Pole,h]; simp [he]
  · intro j hj y hy
    exact not_lt.mpr (reg y (by
      intro ey
      apply hy.2 0 (Nat.pos_of_ne_zero hj)
      rw [ey,one_pow]))
  · intro _
    rw [h,neg_neg]
    exact point e he

open II177

def datum : Data 3 2 Bool (fun _ => Unit) :=
  exampleData 3 2 (fun i => if i then X^3+X^2+X-1 else X^3+X^2-1)
    (fun _ => 1) (fun _ => 1) (fun _ _ => 1) (by intros; decide)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
set_option maxHeartbeats 3000000 in
theorem example210 (k : Type) [Field k] [CharP k 3] [IsAlgClosed k] : tests k datum ∧ ¬ H1 3 2 (fun i => red k (datum.A i)) := by
  let P (i : Bool) : k[X] := if i then X^3+X^2+X-1 else X^3+X^2-1
  have A (i) : red k (datum.A i) = P i := by cases i <;> simp [datum,exampleData,reduce,P]
  have B (i) : red k (datum.B i) = 1 := by simp [datum,exampleData,reduce]
  have Z : (3:k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3
  have two : (2:k) = -1 := by linear_combination Z
  have one (i) : (P i).eval 1 ≠ 0 := by
    cases i <;> simp [P] <;> intro e <;> apply (one_ne_zero : (1:k) ≠ 0) <;> linear_combination Z - e
  have nz (i) : P i ≠ 0 := fun h => one i (by rw [h,eval_zero])
  have root (i) : ∃ x : kˣ, (P i).IsRoot (x:k) := by
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (P i) (by
      intro h
      have e := coeff_eq_zero_of_degree_lt (p := P i) (n := 3) (by rw [h]; decide)
      cases i <;> simp [P,coeff_X_pow,coeff_X,coeff_one] at e)
    have ne : x ≠ 0 := by intro e; subst x; cases i <;> simp [IsRoot,P] at hx
    exact ⟨Units.mk0 x ne,hx⟩
  have all (i) (y : kˣ) (h : (P i).IsRoot (y:k)) : Periodic 2 y ∧ orderOf y = 13 := by
    let x := (y:k)
    have eq : x^13 = 1 := by
      change (P i).eval x = 0 at h
      cases i <;> simp [P] at h
      · linear_combination ((1)*x^0+(1)*x^2+(1)*x^3+(1)*x^4+(-1)*x^5+(-1)*x^6+(1)*x^8+(-1)*x^9+(1)*x^10) * h + ((-1)*x^5+(-1)*x^6+(1)*x^8) * Z
      · linear_combination ((1)*x^0+(1)*x^1+(-1)*x^2+(1)*x^3+(1)*x^4+(1)*x^5+(-1)*x^7+(-1)*x^9+(1)*x^10) * h + ((-1)*x^2+(-1)*x^6+(-1)*x^7+(1)*x^10) * Z
    have py : y^13 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact eq)
    refine ⟨⟨12,by decide,?_⟩,?_⟩
    · exact (pow_eq_pow_of_modEq (show Nat.ModEq 13 (2^12) 1 by decide) py).trans (pow_one _)
    · rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp (orderOf_dvd_of_pow_eq_one py) with e|e
      · rw [orderOf_eq_one_iff.mp e] at h
        exact False.elim (one i h)
      exact e
  simp only [← A] at root all
  have mult (i) (x : kˣ) (hx : (red k (datum.A i)).IsRoot (x:k)) : (red k (datum.A i)).rootMultiplicity (x:k) = 1 := by
      apply simple hx
      rw [A]
      cases i <;> simp [IsRoot,P,derivative_pow,Z,two]
      intro h
      have ex : (x:k) = 1 := by linear_combination -h
      apply one true
      rw [← ex,← A]
      exact hx
  refine ⟨?_,?_⟩
  case refine_2 =>
    intro h
    obtain ⟨x,n,hx,bad⟩ := h.2 false 1 true 1 (by unfold valid; decide) (by unfold valid; decide) (by decide) 1
    have mul (y : kˣ) (hy : Periodic 2 y) :
        (red k (datum.A false)).rootMultiplicity ((y^2:kˣ):k) =
          (red k (datum.A true)).rootMultiplicity (y:k) := by
      have neg : ¬ (red k (datum.A true)).IsRoot ((-y:kˣ):k) := by
        intro hneg
        have h1 := (cycleOrder (by decide : 2 ≤ 2) hy).2
        have h2 := (all true _ hneg).2
        have e : y^13 = 1 := by
          have h3 := pow_orderOf_eq_one (-y)
          rw [h2] at h3
          have d : orderOf y ∣ 2*13 := orderOf_dvd_of_pow_eq_one (by
            rw [pow_mul,← neg_sq y,← pow_mul,Nat.mul_comm,pow_mul,h3,one_pow])
          obtain ⟨j,hj⟩ := h1.symm.dvd_of_dvd_mul_left d
          rw [hj,pow_mul,pow_orderOf_eq_one,one_pow]
        have u := pow_orderOf_eq_one (-y)
        rw [h2,show (-y)^13 = -(y^13) by rw [Odd.neg_pow (by decide : Odd 13)],e] at u
        have v : (-1:k) = 1 := by simpa using congrArg Units.val u
        apply (one_ne_zero : (1:k) ≠ 0)
        linear_combination Z + v
      have fac : (red k (datum.A false)).eval ((y^2:kˣ):k) =
          -(red k (datum.A true)).eval (y:k) * (red k (datum.A true)).eval ((-y:kˣ):k) := by
        simp [A,P]
        linear_combination - (y:k)^2 * Z
      have iff : (red k (datum.A false)).IsRoot ((y^2:kˣ):k) ↔
          (red k (datum.A true)).IsRoot (y:k) := by
        unfold IsRoot at *
        rw [fac]
        rw [mul_eq_zero,neg_eq_zero,or_iff_left neg]
      by_cases r : (red k (datum.A true)).IsRoot (y:k)
      · rw [mult _ _ (iff.mpr r),mult _ _ r]
      rw [rootMultiplicity_eq_zero (mt iff.mp r),rootMultiplicity_eq_zero r]
    let f (i : ℕ) := ((red k (datum.A false)).rootMultiplicity ((x^(2^i):kˣ):k) : ℚ)
    have E := Finset.sum_range_sub f n
    have en : f n = f 0 := by simp only [f,hx.2,pow_zero,pow_one]
    rw [en,sub_self,Finset.sum_sub_distrib,sub_eq_zero] at E
    apply bad
    rw [one_mul]
    simp only [cyc,pow_one]
    refine E.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    have per : Periodic 2 (x^(2^i)) := ⟨n,hx.1,by rw [← pow_mul,Nat.mul_comm,pow_mul,hx.2]⟩
    unfold f
    rw [pow_succ 2 i,pow_mul,mul _ per]
  apply periodicTest datum (by decide) (by decide) 13 _ root all
  · intro i j x hi hj
    by_contra h
    cases i <;> cases j <;> simp [IsRoot,A,P] at hi hj h
    · apply x.ne_zero; linear_combination hj - hi
    · apply x.ne_zero; linear_combination hi - hj
  · intro i
    obtain ⟨x,hx⟩ := root i
    have free : Free 2 (red k (datum.A i)) x :=
      ⟨(all i x hx).1,hx,fun y hy ey => hy.1 (all i y ey).1⟩
    have m : (red k (datum.A i)).rootMultiplicity (x:k) = 1 := by
      apply simple hx
      rw [A]
      cases i <;> simp [IsRoot,P,derivative_pow,Z,two]
      intro h
      have ex : (x:k) = 1 := by linear_combination -h
      apply one true
      rw [← ex,← A]
      exact hx
    change _ ∧ ∃ y, Free 2 (red k (datum.A i)) y ∧ (red k (datum.B i)).rootMultiplicity (y:k) < _
    exact ⟨⟨x,free,by simp [m]⟩,x,free,by simp [m,B]⟩
  · intro i
    refine generalH3 k datum i (fun _ => redX k) (fun _ => rfl) (Function.injective_of_subsingleton _)
      (by simp [B]) (by simp [B]) ?_
    intro e he
    refine ⟨-1,⟨by norm_num,fun j hj => ?_⟩,?_,?_⟩
    · interval_cases j
      intro h
      have m : (-1:k) = 1 := by simpa using congrArg Units.val h
      apply (one_ne_zero : (1:k) ≠ 0)
      linear_combination Z + m
    · intro h
      have := (all i _ h).2
      have d := orderOf_dvd_of_pow_eq_one (show (-1:kˣ)^2 = 1 by simp)
      rw [this] at d
      norm_num at d
    · rw [B,rootMultiplicity_eq_zero (by simp [IsRoot]), Nat.cast_zero,mul_zero]
      exact ne_of_lt (by norm_num; positivity)
  · intro i
    change red k (datum.A i) * red k (datum.B i) * red k (datum.B i) ≠ 0
    simp [A,B,nz]
end II216
