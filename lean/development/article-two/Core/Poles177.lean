import Core.LevelPole175
import Core.Window174
noncomputable section
namespace II177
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

theorem univH3 (k : Type) [Field k] [CharP k l] [hp : Fact l.Prime] [IsAlgClosed k]
    (t : Data l q I G) (i : I) (p : ∀ g, red k (t.p i g) = X)
    (a : ∀ g, t.a i g = 1) (b : Function.Injective (t.b i))
    (A : red k (t.A i) = 1-X) (B : red k (t.B i) = 1)
    (hq : 2 ≤ q) (cop : Nat.Coprime q l) : H3 k t i := by
  refine generalH3 k t i p a b (by simp [B]) (by simp [B]) ?_
  intro e he
  have qn : (q:k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k l]
    exact hp.out.coprime_iff_not_dvd.mp cop.symm
  obtain ⟨z,hz⟩ := II174.Orbit.root qn
  let y := Units.mk0 z (hz.ne_zero (by omega))
  have ne := hz.ne_one hq
  refine ⟨y,⟨?_,?_⟩,?_,?_⟩
  · rw [pow_one]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz.pow_eq_one)
  · intro j hj
    have : j = 0 := by omega
    rw [this,pow_zero,pow_one]
    exact fun h => ne (congrArg Units.val h)
  · simpa [A,y,sub_eq_zero] using ne.symm
  · have hl : (1:ℚ) < l := by exact_mod_cast hp.out.one_lt
    rw [B,rootMultiplicity_eq_zero (by simp [IsRoot]),Nat.cast_zero,mul_zero]
    exact ne_of_lt (mul_pos (sub_pos.mpr hl) (by exact_mod_cast he))

theorem familyH3 (k : Type) [Field k] [CharP k 3]
    (t : Data 3 2 I G) (i : I) (p : ∀ g, red k (t.p i g) = X)
    (a : ∀ g, t.a i g = 1) (b : Function.Injective (t.b i))
    (c : ℕ) (_hc : 0 < c) (cop : c.Coprime 6)
    (A : red k (t.A i) = (1-X)*(∑ j ∈ Finset.range c, (X:k[X])^j)^2)
    (B : red k (t.B i) = 1+X^c) : H3 k t i := by
  have two : (2:k) ≠ 0 := by
    have h : ((2:ℕ):k) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff k 3]; decide
    simpa using h
  have one : (1:k)+1 ≠ 0 := by simpa [one_add_one_eq_two] using two
  have ne : (-1:k) ≠ 1 := by intro h; exact one (by nth_rw 1 [← h]; simp)
  have cp := Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) cop
  have odd := cp.odd_of_right
  have cn : (c:k) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff k 3]
    exact Nat.prime_three.coprime_iff_not_dvd.mp
      (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) cop).symm
  refine generalH3 k t i p a b (by simpa [B] using one) ?_ ?_
  · intro j hj y hy bad
    rw [B,eval_add,eval_one,eval_pow,eval_X] at bad
    have yc : (y:k)^c = -1 := eq_neg_of_add_eq_zero_right bad
    have yc2 : (y^2)^c = 1 := by
      apply Units.ext
      rw [← pow_mul,Nat.mul_comm,pow_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,yc]
      simp
    have d := orderOf_dvd_of_pow_eq_one yc2
    have e : orderOf (y^2) ∣ 2^j := orderOf_dvd_of_pow_eq_one
      (by rw [← pow_mul,Nat.mul_comm,pow_mul,hy.1,one_pow])
    have o : orderOf (y^2) = 1 := Nat.eq_one_of_dvd_one
      ((cp.pow_right j).gcd_eq_one ▸ Nat.dvd_gcd d e)
    exact hy.2 1 hj (by rw [pow_one,← orderOf_eq_one_iff]; exact o)
  · intro e _
    let y := Units.mk0 (-1:k) (by simp)
    refine ⟨y,⟨?_,?_⟩,?_,?_⟩
    · apply Units.ext; simp [y]
    · intro j hj
      have : j = 0 := by omega
      rw [this,pow_zero,pow_one]
      exact fun h => ne (congrArg Units.val h)
    · rw [A,eval_mul,eval_sub,eval_one,eval_X,eval_pow,eval_finsetSum]
      refine mul_ne_zero (sub_ne_zero.mpr ne.symm) (pow_ne_zero _ ?_)
      simp only [eval_pow,eval_X]
      intro h
      have g := geom_sum_mul (-1:k) c
      change ∑ j ∈ Finset.range c, (-1:k)^j = 0 at h
      rw [h,zero_mul,odd.neg_one_pow] at g
      exact ne (sub_eq_zero.mp g.symm)
    · have h : (red k (t.B i)).rootMultiplicity (y:k) = 1 := by
        apply simple
        · simp [B,IsRoot,y,odd.neg_one_pow]
        · rw [B,derivative_add,derivative_one,zero_add,derivative_X_pow,
            IsRoot,eval_mul,eval_C,eval_pow,eval_X]
          exact mul_ne_zero cn (pow_ne_zero _ y.ne_zero)
      rw [h]
      norm_num
      intro eq
      have H : 3 = 2*e := by exact_mod_cast eq
      omega
end II177
