import Exact.ContactBasis

/-! Rotational invariance of a quotient in the formal fraction field
forces it to be constant. The proof compares initial coefficients. -/
noncomputable section
namespace ArticleI
open PowerSeries Finset
variable {p i j : ℕ} {u v : Series}

theorem firstProduct (a : ∀ l < i, coeff l u = 0) (b : ∀ l < j, coeff l v = 0) :
    coeff (i+j) (u*v) = coeff i u * coeff j v := by
  rw [coeff_mul,sum_eq_single (i,j)]
  · rintro ⟨l,m⟩ h e
    have d : l+m = i+j := mem_antidiagonal.mp h
    change coeff l u * coeff m v = 0
    by_cases t : l < i
    · rw [a l t,zero_mul]
    have s : m < j := by
      by_contra z
      exact e (Prod.ext (by dsimp;omega) (by dsimp;omega))
    rw [b m s,mul_zero]
  · simp

theorem initialRotation (g : Rot p) (a : ∀ l < i, coeff l u = 0) :
    ∀ l < i, coeff l (rotate g u) = 0 := by
  intro l t
  change coeff l (rescale _ _) = 0
  rw [coeff_rescale,a l t,mul_zero]

theorem equalInitial (hp : p.Prime) (a : ∀ l < i, coeff l u = 0)
    (b : ∀ l < j, coeff l v = 0) (nu : coeff i u ≠ 0) (nv : coeff j v ≠ 0)
    (inv : ∀ g : Rot p, u * rotate g v = v * rotate g u) : i = j := by
  let d := p^(i+j+1)
  have bd : i+j < d := (Nat.lt_two_pow_self (n:=i+j+1)).trans_le'
    (by omega) |>.trans_le (Nat.pow_le_pow_left hp.two_le _)
  let : NeZero d := ⟨(show 0 < d by omega).ne'⟩
  obtain ⟨w,hw⟩ := (enoughK d).prim
  let g : Rot p := ⟨Units.mk0 w (hw.ne_zero (NeZero.ne d)),i+j+1,
    Units.ext (by rw [Units.val_pow_eq_pow_val];exact hw.pow_eq_one)⟩
  have E := congrArg (coeff (i+j)) (inv g)
  rw [firstProduct a (initialRotation g b),add_comm i j,firstProduct b (initialRotation g a)] at E
  change coeff i u * coeff j (rescale _ _) = coeff j v * coeff i (rescale _ _) at E
  rw [coeff_rescale,coeff_rescale] at E
  apply hw.pow_inj (by omega : i < d) (by omega : j < d)
  apply mul_left_cancel₀ (mul_ne_zero nu nv)
  change _ * rootVal p g ^ i = _ * rootVal p g ^ j
  linear_combination -E

theorem fixedRatio (hp : p.Prime) (nz : u ≠ 0)
    (inv : ∀ g : Rot p, u * rotate g v = v * rotate g u) : ∃ c : K, v = c • u := by
  classical
  have h : ∃ i, coeff i u ≠ 0 := by
    by_contra! h
    exact nz ((forall_coeff_eq_zero u).mp h)
  let i := Nat.find h
  let c := coeff i v / coeff i u
  refine ⟨c,?_⟩
  let w := v - c • u
  have ni : coeff i u ≠ 0 := Nat.find_spec h
  have z : coeff i w = 0 := by simp [w,c,div_mul_cancel₀ _ ni]
  have e (g : Rot p) : u * rotate g w = w * rotate g u := by
    rw [show w = _ from rfl,map_sub,map_smul,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,inv]
  by_contra ne
  have t : ∃ j, coeff j w ≠ 0 := by
    by_contra! a
    exact ne (sub_eq_zero.mp ((forall_coeff_eq_zero w).mp a))
  have a := equalInitial hp (fun l hl => not_not.mp (Nat.find_min h hl))
    (fun l hl => not_not.mp (Nat.find_min t hl)) ni (Nat.find_spec t) e
  exact Nat.find_spec t (a ▸ z)
end ArticleI
