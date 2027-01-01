import Core.Examples177
import Core.LevelPole175
import Core.Window174
noncomputable section
namespace II198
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
def datum : Data 11 4 Unit (fun _ => Unit) :=
  exampleData 11 4 (fun _ => (X-3)*(X^2-3)) (fun _ => 1) (fun _ => 1)
    (fun _ _ => 1) (by intros; decide)
variable (k : Type) [Field k] [CharP k 11] [IsAlgClosed k]
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
theorem example54 : tests k datum := by
  let f := ZMod.castHom (show 11 ∣ 11 from dvd_refl _) k
  have c : (3:k)^4 = 4 := by simpa [map_ofNat] using congrArg f (show (3:ZMod 11)^4 = 4 by decide)
  have d : (4:k)^4 = 3 := by simpa [map_ofNat] using congrArg f (show (4:ZMod 11)^4 = 3 by decide)
  have nz : (3:k) ≠ 0 := by
    intro h
    exact (by decide : (3:ZMod 11) ≠ 0) (f.injective (by simpa [map_ofNat] using h))
  have ne : (3:k)^2 ≠ 3 ∧ (3:k)^2 ≠ 4 := by
    constructor <;> intro h
    · exact (by decide : (3:ZMod 11)^2 ≠ 3) (f.injective (by simpa [map_ofNat] using h))
    · exact (by decide : (3:ZMod 11)^2 ≠ 4) (f.injective (by simpa [map_ofNat] using h))
  let x : kˣ := Units.mk0 3 nz
  have per : Periodic 4 x := by
    refine ⟨2,by decide,Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val,show 4^2 = 4*4 by decide,pow_mul]
    exact (congrArg (· ^ 4) c).trans d
  let P : k[X] := (X-3)*(X^2-3)
  have free : Free 4 P x := by
    refine ⟨per,by simp [P,x],fun y h e => ?_⟩
    simp [P,sub_eq_zero] at e
    rcases e with e|e
    · exact h.1 (by rwa [show y = x from Units.ext e])
    obtain ⟨n,hn⟩ := h.2
    have hh (i : ℕ) : ((y:k)^2)^(4^i) = 3 ∨ ((y:k)^2)^(4^i) = 4 := by
      induction i with
      | zero => simp [e]
      | succ i ih =>
        rw [pow_succ 4 i,pow_mul]
        rcases ih with a|a
        · exact .inr (by rw [a,c])
        · exact .inl (by rw [a,d])
    specialize hh n
    rw [← pow_mul,mul_comm,pow_mul,← Units.val_pow_eq_pow_val,hn] at hh
    exact hh.elim ne.1 ne.2
  have nP : P ≠ 0 := by
    intro h
    have := congrArg (eval (0:k)) h
    simp [P,nz] at this
  have mult : P.rootMultiplicity (x:k) = 1 := by
    rw [show P = (X-C 3)*(X^2-3) by simp [P,map_ofNat],rootMultiplicity_mul (by simpa [P,map_ofNat] using nP)]
    change rootMultiplicity (3:k) _ + rootMultiplicity (3:k) _ = _
    rw [rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero (show ¬ IsRoot (X^2-3:k[X]) 3 by
      simp [IsRoot,sub_eq_zero,ne.1])]
  have A (i) : red k (datum.A i) = P := by simp [datum,exampleData,reduce,P]
  have B (i) : red k (datum.B i) = 1 := by simp [datum,exampleData,reduce]
  apply prop28 datum (by decide) (by decide)
  refine ⟨fun i => ?_,?_,fun i => ?_,fun i => ?_⟩
  · change red k (datum.A i) * red k (datum.B i) * red k (datum.B i) ≠ 0
    simp [A,B,nP]
  · obtain ⟨T,ht⟩ := greatestExists nP ⟨x,per,free.2.1⟩
    exact singleCycles (by decide) _ (fun _ => T) (fun i => by rw [A]; exact ht)
  · change H2 11 4 (red k (datum.A i)) (red k (datum.B i))
    rw [A,B]
    exact ⟨⟨x,free,by simp [mult]⟩,x,free,by simp [mult]⟩
  · refine generalH3 k datum i (fun _ => redX k) (fun _ => rfl) (Function.injective_of_subsingleton _)
      (by simp [B]) (by simp [B]) ?_
    intro e he
    refine ⟨-1,⟨by norm_num,fun j hj => ?_⟩,?_,?_⟩
    · interval_cases j
      intro h
      have m : (-1:k) = 1 := by simpa [map_ofNat] using congrArg Units.val h
      exact (by decide : (-1:ZMod 11) ≠ 1) (f.injective (by simpa [map_ofNat] using m))
    · rw [A]
      have m : (-1:k) ≠ 3 := fun h => (by decide : (-1:ZMod 11) ≠ 3) (f.injective (by simpa [map_ofNat] using h))
      have w : (1:k) ≠ 3 := fun h => (by decide : (1:ZMod 11) ≠ 3) (f.injective (by simpa [map_ofNat] using h))
      simp [P,sub_eq_zero,m,w]
    · rw [B]
      rw [rootMultiplicity_eq_zero (by simp [IsRoot]), Nat.cast_zero,mul_zero]
      exact ne_of_lt (by norm_num; positivity)

omit [CharP k 11] [IsAlgClosed k] in
theorem failure (z : k) (h : (z-3)*(z^2-3) ≠ 0) :
    ((z^2-3)*((z^2)^2-3)) / ((z-3)*(z^2-3)) = (z^4-3)/(z-3) := by
  apply (div_eq_div_iff h (left_ne_zero_of_mul h)).mpr
  ring
end II198
