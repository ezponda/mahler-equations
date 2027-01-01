import Core.Detect246
noncomputable section
namespace II247
open II246 II176 Finsupp
variable {k : Type} [Field k] (f : kˣ →* ℂ) {m n : ℕ}
theorem cancel (inj : Function.Injective f) (hm : 0 < m)
    (card : Nat.card (rootsOfUnity m k) = m) (d : kˣ →₀ ℚ) (h : ¬ m ∣ n) :
    hat f (pull m d) n = 0 := by
  classical
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨z,hz⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α:=rootsOfUnity m k)).mp inferInstance
  rw [card] at hz
  have ne : f z.val ^ n ≠ 1 := by
    intro eq
    rw [← map_pow,← map_one f] at eq
    have H : z^n = 1 := Subtype.ext (inj eq)
    exact h (hz ▸ orderOf_dvd_of_pow_eq_one H)
  have E (x) : pull m d (x*z.val) = pull m d x := by
    rw [pull_apply hm,pull_apply hm,mul_pow,(mem_rootsOfUnity _ _).mp z.property,mul_one]
  have H : hat f (pull m d) n * f z.val ^ n = hat f (pull m d) n := by
    unfold hat Finsupp.sum
    rw [Finset.sum_mul]
    apply Finset.sum_equiv (Equiv.mulRight z.val)
    · intro x
      change x ∈ _ ↔ x*z.val ∈ _
      simp only [mem_support_iff,E]
    intro x _
    simp [E,map_mul,mul_pow,mul_assoc]
  by_contra hn
  exact ne (mul_left_cancel₀ hn (H.trans (mul_one _).symm))
variable [IsAlgClosed k]
theorem image (hm : 0 < m) (card : Nat.card (rootsOfUnity m k) = m)
    (d : kˣ →₀ ℚ) (r : ℕ) :
    hat f (pull m d) (m*r) = m * hat f d r := by
  let : NeZero m := ⟨hm.ne'⟩
  rw [← push,Wpull card]
  simp [hat,Finsupp.sum,Finset.mul_sum,mul_assoc,hm.ne']
theorem sub (a b : kˣ →₀ ℚ) (r : ℕ) :
    hat f (a-b) r = hat f a r - hat f b r := by
  let L : (kˣ →₀ ℚ) →+ ℂ := Finsupp.liftAddHom fun x =>
    { toFun := fun u : ℚ => (u:ℂ)*f x^r
      map_zero' := by simp
      map_add' := by intros; simp [add_mul] }
  exact map_sub L a b
theorem scale (a : kˣ →₀ ℚ) (v : ℚ) (r : ℕ) :
    hat f (v • a) r = (v:ℂ)*hat f a r := by
  by_cases hv : v = 0
  · simp [hv,hat]
  simp [hat,Finsupp.sum,Finset.mul_sum,mul_assoc,hv]
end II247
