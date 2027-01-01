import Exact.Cap

/-! The finite collision over the coefficient field. Coordinates of the
cofactor come from all elements of bounded cost, with no chosen basis. -/
noncomputable section
namespace ArticleI
open MvPolynomial

-- Retain the argument order of the coefficient shorthand used by these proofs.
local syntax:max "mvCoeff " term:arg term:arg : term
macro_rules | `(mvCoeff $a $p) => `(AddMonoidAlgebra.coeff $p $a)

open scoped Classical
variable {ι : Type} [Fintype ι] {E : List ℤ} {s : Constants} {H M L d u T n : ℕ}
variable {α : K} {A : MvPolynomial ι K}

def naturalDigits (x : Digits ι E d L) : Slots ι E d → ℤ := fun i => (x i).val
def cofactor (y : Codes ι s d T) := boxPoly fun i => (y i).val
def imageForm (α : K) (A : MvPolynomial ι K) (z : Digits ι E d L × Codes ι s d T) :=
  boxPoly (collapsed E α (naturalDigits z.1)) + A * cofactor z.2

theorem imageWithin (p : Within (u+1) A) (z : Digits ι E d L × Codes ι s d T) :
    Within (d+u) (imageForm α A z) :=
  withinAdd (withinRaise (boxWithin _) (Nat.le_add_right _ _)) (withinMul p (boxWithin _))

theorem imagePrices (ha : α ∈ s) (h : Prices s n A)
    (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (nd : E.Nodup) (lh : L ≤ H)
    (ht : 4*H ≤ T) (pos : 0 < H) (z : Digits ι E d L × Codes ι s d T) :
    Prices s (T+(n+Fintype.card (Cube ι d)+1)) (imageForm α A z) := by
  let a := Fintype.card (Cube ι d)
  have bound (i : Cube ι d) : Weight s (L+H+E.length) (collapsed E α (naturalDigits z.1) i) := by
    apply Weight.sum
    · rw [Finset.card_univ,Fintype.card_fin];exact Nat.lt_two_pow_self.le
    intro j _
    apply Weight.mul
    · exact weightInteger _ (by simp [naturalDigits])
    · apply Weight.raise (weightPow (Weight.atom _ ha) _)
      have := (range _ (E.get_mem j)).2
      unfold centre
      omega
  have v := pricesBoxMul h (a:=fun i => (z.2 i).val) fun i => (z.2 i).property
  have := slotBound range nd
  exact pricesRaise (pricesAdd (pricesRaise (boxPrices bound)
    (show L+H+E.length ≤ n+T+a by omega)) v) (by unfold a;omega)

theorem collision (ha : α ∈ s) (p : Within (u+1) A) (h : Prices s n A) (nz : A ≠ 0)
    (range : ∀ x ∈ E, 0 ≤ x ∧ x ≤ H) (nd : E.Nodup) (lh : L ≤ H)
    (ht : 4*H ≤ T) (pos : 0 < H)
    (size : Fintype.card (Codes ι s (d+u) (T+(n+Fintype.card (Cube ι d)+1))) <
      Fintype.card (Digits ι E d L × Codes ι s d T)) :
    ∃ c : Slots ι E d → ℤ, (∀ i, (c i).natAbs ≤ 2^L) ∧ candidate E c ≠ 0 ∧
      A ∣ boxPoly (collapsed E α c) := by
  let F : Digits ι E d L × Codes ι s d T →
      Codes ι s (d+u) (T+(n+Fintype.card (Cube ι d)+1)) := fun z i =>
    ⟨_,imagePrices ha h range nd lh ht pos z (expo i)⟩
  obtain ⟨⟨x,y⟩,⟨x',y'⟩,different,e⟩ := Fintype.exists_ne_map_eq_of_card_lt F size
  have eq : imageForm α A (x,y) = imageForm α A (x',y') :=
    boxExt (imageWithin p _) (imageWithin p _) fun i => congrArg Subtype.val (congrFun e i)
  change boxPoly (collapsed E α (naturalDigits x)) + A*cofactor y =
    boxPoly (collapsed E α (naturalDigits x')) + A*cofactor y' at eq
  let c := fun i => naturalDigits x i - naturalDigits x' i
  refine ⟨c,?_,?_,cofactor y'-cofactor y,?_⟩
  · intro i
    have := (x i).isLt
    have := (x' i).isLt
    unfold c naturalDigits
    omega
  · intro zero
    have same : x = x' := by
      funext i
      have u := candidateCoeff range nd c i
      rw [zero,MvPolynomial.coeff_zero, Finsupp.zero_apply] at u
      have v : c i = 0 := by exact_mod_cast u.symm
      unfold c naturalDigits at v
      exact Fin.ext (by omega)
    subst x'
    have g := mul_left_cancel₀ nz (add_left_cancel eq)
    have t : y = y' := by
      funext i
      apply Subtype.ext
      have j := congrArg (fun Q => AddMonoidAlgebra.coeff Q (expo i)) g
      simpa only [cofactor,boxCoeff] using j
    exact different (Prod.ext rfl t)
  · have g : boxPoly (collapsed E α c) =
        boxPoly (collapsed E α (naturalDigits x)) - boxPoly (collapsed E α (naturalDigits x')) := by
      simp only [boxPoly,collapsed,c,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,map_sub]
    rw [g,mul_sub]
    linear_combination eq
end ArticleI
