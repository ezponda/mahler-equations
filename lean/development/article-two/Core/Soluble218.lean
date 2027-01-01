import Core.Degree218
import Core.Examples177
import Core.LevelPole175
import Core.Window174
noncomputable section
namespace II218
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

def data24 : Data 2 3 Unit (fun _ => Unit) :=
  exampleData 2 3 (fun _ => 1-X) (fun _ => 1) (fun _ => (1-X)*(X^3-X))
    (fun _ _ => 1) (by intros; decide)
local instance primeTwo218 : Fact (Nat.Prime 2) := ⟨by decide⟩
theorem tests24 (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] : tests k data24 := by
  have A (i) : red k (data24.A i) = 1-X := by simp [data24,exampleData,reduce]
  have B (i) : red k (data24.B i) = 1 := by simp [data24,exampleData,reduce]
  have D (i) : red k (data24.D i) = (1-X)*(X^3-X) := by simp [data24,exampleData,reduce]
  have an : (1-X:k[X]) ≠ 0 := by intro e; have := congrArg (eval (0:k)) e; simp at this
  have qn : ((3:ℕ):k) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff k 2];decide
  obtain ⟨T,ht⟩ := greatestExists (q := 3) an ⟨1,⟨1,by decide,by simp⟩,by simp⟩
  have hh : H1 2 3 (fun i => red k (data24.A i)) := by
    apply singleCycles (by decide) _ (fun _ => T)
    intro i
    rw [A]
    exact ht
  obtain ⟨a,b⟩ := h1 data24 hh
  refine ⟨fun i => ?_,a,b,fun i => ?_⟩
  · rw [A,B,D,mul_one]
    refine mul_ne_zero an (mul_ne_zero an ?_)
    intro e
    have := congrArg (fun p : k[X] => p.coeff 3) e
    simp [coeff_X_pow,coeff_X] at this
  have hg : H3 k data24 i := by
    refine generalH3 k data24 i (fun _ => redX k) (fun _ => rfl) (Function.injective_of_subsingleton _)
      (by simp [B]) (by simp [B]) ?_
    intro e he
    obtain ⟨z,hz⟩ := II174.Orbit.root qn
    let x := Units.mk0 z (hz.ne_zero (by decide))
    have xn : x ≠ 1 := fun h => hz.ne_one (by decide) (congrArg Units.val h)
    refine ⟨x,⟨by rw [pow_one]; exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz.pow_eq_one),?_⟩,?_,?_⟩
    · intro j hj
      interval_cases j
      simpa using xn
    · rw [A,eval_sub,eval_one,eval_X]
      exact sub_ne_zero.mpr (Ne.symm (hz.ne_one (by decide)))
    · rw [B,rootMultiplicity_eq_zero (by simp [IsRoot]), Nat.cast_zero,mul_zero]
      exact ne_of_lt (by norm_num; positivity)
  refine ⟨?_,?_,h3 data24 i (by decide) (by decide) (by rw [A];exact an) (by rw [B];exact one_ne_zero) hg⟩
  · rw [A,B,D]
    rintro ⟨u,v,e,h⟩
    exact pair u v e (by simpa using h)
  · rw [A]
    rintro n ⟨f,e⟩
    have m : (1-X:k[X]).rootMultiplicity 1 = 1 :=
      simple (by simp [IsRoot]) (by simp [IsRoot])
    apply noSolve (by decide : 3 ≤ 3) (by decide : Nat.Coprime 3 2) qn _ (-X) an (by simp)
      1 _ _ 3 n.val qn f
    · simpa using e
    · intro y hy
      simp only [IsRoot,eval_sub,eval_one,eval_X,sub_eq_zero]
      exact fun h => hy (Units.ext h.symm)
    · rw [Units.val_one,m,rootMultiplicity_eq_zero (by simp [IsRoot])];decide
end II218
