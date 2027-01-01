import Core.Order175
noncomputable section
namespace II176
open II175 II106 II174 II155 Polynomial Finset
open scoped Classical
variable {k : Type} [Field k] {q l : ℕ}

theorem ordDiv {a b : RatFunc k} (an : a ≠ 0) (bn : b ≠ 0) (x : kˣ) :
    ord (a/b) x = ord a x - ord b x := by
  have e := ord_mul _ _ (div_ne_zero an bn) bn x
  rw [div_mul_cancel₀ _ bn] at e
  exact eq_sub_of_add_eq e.symm

theorem point (y : kˣ) (z : ℤ) :
    ∃ r : RatFunc k, r ≠ 0 ∧ ∀ x : kˣ, ord r x = if x=y then (z:ℚ) else 0 := by
  let a := rf (X - C (y:k))
  have an : a ≠ 0 := (map_ne_zero_iff _ embInj).mpr (X_sub_C_ne_zero _)
  refine ⟨a^z.toNat / a^(-z).toNat, div_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ an),fun x => ?_⟩
  rw [ordDiv (pow_ne_zero _ an) (pow_ne_zero _ an),ord_pow a an,ord_pow a an]
  unfold a
  rw [ordRF]
  by_cases e : x=y
  · subst x
    simp only [rootMultiplicity_X_sub_C_self,Nat.cast_one,mul_one,ite_true]
    exact_mod_cast (show (z.toNat:ℤ) - (-z).toNat = z by omega)
  · have h : ¬ (X-C (y:k)).IsRoot (x:k) := by
      simp [IsRoot,sub_eq_zero,show (x:k) ≠ y from fun h => e (Units.ext h)]
    simp [rootMultiplicity_eq_zero h,e]

theorem realize (u : kˣ →₀ ℚ) :
    ∃ (r : RatFunc k) (n : ℕ), r ≠ 0 ∧ 0 < n ∧ ∀ x : kˣ, ord r x = n * u x := by
  suffices H : ∀ s : Finset kˣ, ∃ (r : RatFunc k) (n : ℕ), r ≠ 0 ∧ 0 < n ∧
      ∀ x : kˣ, ord r x = if x ∈ s then n * u x else 0 by
    obtain ⟨r,n,rn,np,e⟩ := H u.support
    refine ⟨r,n,rn,np,fun x => ?_⟩
    rw [e]
    split
    · rfl
    · next h => simp [Finsupp.notMem_support_iff.mp h]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,1,one_ne_zero,one_pos,fun x => by simpa using ord_pow (1:RatFunc k) one_ne_zero x 0⟩
  | @insert y s hy ih =>
    obtain ⟨r,n,rn,np,e⟩ := ih
    obtain ⟨a,an,f⟩ := point y (u y).num
    refine ⟨r^(u y).den * a^n,n*(u y).den,mul_ne_zero (pow_ne_zero _ rn) (pow_ne_zero _ an),
      Nat.mul_pos np (u y).den_pos,fun x => ?_⟩
    rw [ord_mul _ _ (pow_ne_zero _ rn) (pow_ne_zero _ an),ord_pow _ rn,ord_pow _ an,e,f,Nat.cast_mul]
    simp only [mem_insert]
    by_cases h : x = y
    · subst x
      simp [hy,mul_assoc]
    · simp only [h,ite_false,false_or]
      split <;> ring
end II176
