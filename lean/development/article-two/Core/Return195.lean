import Core.Pivot195
noncomputable section
namespace II195
open II105 Filter
variable {K E I : Type} [Field K] [Field E] [Algebra K E] {l : ℕ}

theorem suffices64 (hp : l.Prime) (n j : I → ℕ) (pos : ∀ i, 0 < n i)
    (inj : ∀ a b, n a = n b → j a = j b → a = b)
    (R : ℕ → I → AffineRow K I) (v : ℕ → I → E)
    (step : ∀ h i, v h i = rowValue (R h i) (v (h+1)))
    (deep : ∀ᶠ h in atTop, AlgebraicIndependent K (v h))
    (support : ∀ h a b, (R h a).2 b ≠ 0 → j b ≤ j a ∧
      (n b = n a ∨ n b = n a*l ∨ ∃ d : ℕ, 1 < d ∧ ¬ l ∣ d ∧ n b = n a*d))
    (A B : ℕ → ℕ → K)
    (left : ∀ h a, A h (n a) ≠ 0 → (R h a).2 a ≠ 0)
    (right : ∀ h a, B h (n a) ≠ 0 →
      ∃ z, n z = n a*l ∧ j z = j a ∧ (R h a).2 z ≠ 0)
    (test : ∀ h a k, A h (n a) = 0 → B h (n a*l^k) ≠ 0) :
    AlgebraicIndependent K (v 0) := by
  obtain ⟨H,ind⟩ := deep.exists
  suffices ∀ i ≤ H, AlgebraicIndependent K (v i) from this 0 (Nat.zero_le _)
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => exact ind
  | of_succ i hi ih =>
    rw [show v i = _ from funext (step i)]
    apply affine _ _ _ ih
    apply peel hp n j pos inj _ (support i)
    intro a b k eq
    by_cases h : A i (n a) = 0
    · exact Or.inr (right i b (by rw [eq]; exact test i a k h))
    exact Or.inl ⟨a,rfl,rfl,left i a h⟩

theorem necessary64 (k : ℕ) (x y : ℕ → E) (g A B : ℕ → K)
    (step : ∀ i, x i = algebraMap K E (g i) + algebraMap K E (A i) * y i +
      algebraMap K E (B i) * y (i+1)) (left : A 0 = 0) (right : B k = 0) :
    ¬ AlgebraicIndependent K (fun i : Fin (k+1) => x i.val) := by
  intro ai
  let z (i : Fin k) := y (i.val+1)
  let S := Algebra.adjoin K (Set.range z)
  have mem (i : Fin (k+1)) : x i.val ∈ S := by
    rw [step]
    apply S.add_mem
    · apply S.add_mem (S.algebraMap_mem _)
      by_cases h : i.val = 0
      · rw [h,left,map_zero,zero_mul]; exact S.zero_mem
      apply S.mul_mem (S.algebraMap_mem _)
      apply Algebra.subset_adjoin
      exact ⟨⟨i.val-1,by omega⟩,congrArg y (show i.val-1+1 = i.val by omega)⟩
    by_cases h : i.val = k
    · rw [h,right,map_zero,zero_mul]; exact S.zero_mem
    apply S.mul_mem (S.algebraMap_mem _)
    exact Algebra.subset_adjoin ⟨⟨i.val,by omega⟩,rfl⟩
  let u : Fin (k+1) → S := fun i => ⟨_,mem i⟩
  let w : Fin k → S := fun i => ⟨z i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  have hu : AlgebraicIndependent K u := AlgebraicIndependent.of_comp S.val ai
  have top : Algebra.adjoin K (Set.range w) = ⊤ := by
    apply Subalgebra.map_injective (show Function.Injective S.val from Subtype.val_injective)
    rw [AlgHom.map_adjoin,← Set.range_comp,Algebra.map_top,S.range_val]
    rfl
  let : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w)) S :=
    ⟨fun a => isAlgebraic_algebraMap (A := S)
      (⟨a,by rw [top];trivial⟩ : Algebra.adjoin K (Set.range w))⟩
  have H := hu.cardinalMk_le_trdeg.trans
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range w)).trans (Cardinal.mk_range_le))
  simp at H

abbrev Obs (q : ℕ) := {n : ℕ // 0 < n ∧ n.Coprime q} × ℕ
variable {q : ℕ}

theorem cor64 (hp : l.Prime) (hq : 0 < q)
    (D : Set K) (closed : ∀ x ∈ D, ∀ n : ℕ, 0 < n → x^n ∈ D)
    (A B : K → K) (test : ∀ x ∈ D, ∀ k : ℕ, A x = 0 → B (x^(l^k)) ≠ 0)
    (f : K → ℕ → E) (x : K) (hx : x ∈ D)
    (R : ℕ → Obs q → AffineRow K (Obs q))
    (step : ∀ h i, f (x^(q^h*i.1.val)) i.2 = rowValue (R h i)
      (fun z => f (x^(q^(h+1)*z.1.val)) z.2))
    (deep : ∀ᶠ h : ℕ in atTop, AlgebraicIndependent K
      (fun z : Obs q => f (x^(q^h*z.1.val)) z.2))
    (support : ∀ h a b, (R h a).2 b ≠ 0 → b.2 ≤ a.2 ∧
      (b.1.val = a.1.val ∨ b.1.val = a.1.val*l ∨
        ∃ d : ℕ, 1 < d ∧ ¬ l ∣ d ∧ b.1.val = a.1.val*d))
    (left : ∀ h a, A (x^(q^h*a.1.val)) ≠ 0 → (R h a).2 a ≠ 0)
    (right : ∀ h a, B (x^(q^h*a.1.val)) ≠ 0 →
      ∃ z, z.1.val = a.1.val*l ∧ z.2 = a.2 ∧ (R h a).2 z ≠ 0) :
    AlgebraicIndependent K (fun z : Obs q => f (x^z.1.val) z.2) := by
  have H := suffices64 hp (fun i : Obs q => i.1.val) Prod.snd
    (fun i => i.1.property.1) (fun _ _ h g => Prod.ext (Subtype.ext h) g)
    R (fun h z => f (x^(q^h*z.1.val)) z.2) step deep support
    (fun h n => A (x^(q^h*n))) (fun h n => B (x^(q^h*n))) left right
    (fun h a k ha => by
      have hh := test _ (closed x hx _ (Nat.mul_pos (pow_pos hq h) a.1.property.1)) k ha
      rwa [← pow_mul,mul_assoc] at hh)
  simpa using H

theorem converse64 (hp : l.Prime) (cop : l.Coprime q)
    (A B g : K → K) (f : K → ℕ → E) (x : K) (k : ℕ)
    (step : ∀ i : ℕ, let y := x^(l^i)
      f y 0 = algebraMap K E (g y) + algebraMap K E (A y) * f (y^q) 0 +
        algebraMap K E (B y) * f (y^(q*l)) 0)
    (ha : A x = 0) (hb : B (x^(l^k)) = 0) :
    ¬ AlgebraicIndependent K (fun z : Obs q => f (x^z.1.val) z.2) := by
  intro ai
  let e (i : Fin (k+1)) : Obs q := (⟨l^i.val,pow_pos hp.pos _,cop.pow_left _⟩,0)
  have hinj : Function.Injective e := by
    intro i j h
    exact Fin.ext ((pow_right_strictMono₀ hp.one_lt).injective
      (congrArg (fun z : Obs q => z.1.val) h))
  apply necessary64 k (fun i => f (x^(l^i)) 0) (fun i => f ((x^(l^i))^q) 0)
    (fun i => g (x^(l^i))) (fun i => A (x^(l^i))) (fun i => B (x^(l^i))) _ (by simpa) hb
    (ai.comp e hinj)
  intro i
  have hh := step i
  dsimp only at hh ⊢
  rwa [mul_comm q l,pow_mul,← pow_mul x (l^i) l,← pow_succ] at hh

theorem finiteTest (hp : l.Prime) (S T : Finset ℂ)
    (hs : ∀ x ∈ S, ‖x‖ < 1) (ht : ∀ y ∈ T, y ≠ 0) :
    ∃ N : ℕ, ∀ x ∈ S, ∀ k ≥ N, x^(l^k) ∉ T := by
  have H : ∀ᶠ k : ℕ in atTop, ∀ x ∈ S, ∀ y ∈ T, x^(l^k) ≠ y := by
    apply (eventually_all_finset S).mpr
    intro x hx
    apply (eventually_all_finset T).mpr
    intro y hy
    have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hs x hx)).comp
      (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
    exact h.eventually (isOpen_ne.mem_nhds (Ne.symm (ht y hy)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 H
  exact ⟨N,fun x hx k hk h => hN k hk x hx _ h rfl⟩
end II195
