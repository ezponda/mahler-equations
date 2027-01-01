import Core.Solve259
noncomputable section
namespace II260
open II105 II106 II256 II259 PowerSeries
variable {K : Type} [Field K] [CharZero K] {l q u : ℕ} {I J : Type} {G : I → Type}
def obs (f : Germ K) (j r s : ℕ) := theta^[j] (hassePair r s f)
theorem series (hu : 0 < u) (f : Germ K) (j r s m : ℕ) (hm : 0 < m) :
    expand m hm.ne' (obs (expandParameters u hu.ne' f) j r s) =
      C ((u:K)^j) * expand (m*u) (Nat.mul_pos hm hu).ne' (obs f j r s) := by
  rw [obs,hasse_expandParameters,theta_iterate_expand,map_mul,expand_C,← expand_mul]
  rfl
variable [Algebra K ℂ]
def value (α : K) (f : Germ K) (n j r s : ℕ) : ℂ :=
  ∑' k : ℕ, algebraMap K ℂ (coeff k (obs f j r s)) * (algebraMap K ℂ α)^(n*k)
theorem val (hu : 0 < u) (α : K) (f : Germ K) (j r s n : ℕ) :
    value α (expandParameters u hu.ne' f) n j r s =
      algebraMap K ℂ ((u:K)^j) * value α f (n*u) j r s := by
  have inj : Function.Injective (fun m => u*m) := fun _ _ e => Nat.eq_of_mul_eq_mul_left hu e
  unfold value obs
  rw [hasse_expandParameters,theta_iterate_expand,← tsum_mul_left]
  refine (inj.tsum_eq (f := fun k => algebraMap K ℂ (coeff k
    (C ((u:K)^j) * expand u hu.ne' (theta^[j] (hassePair r s f)))) *
    (algebraMap K ℂ α)^(n*k)) ?_).symm.trans ?_
  · intro k hk
    by_contra he
    have nd : ¬u ∣ k := fun ⟨b,hb⟩ => he ⟨b,hb.symm⟩
    exact hk (by simp only [coeff_C_mul,coeff_expand_of_not_dvd u hu.ne' _ nd,mul_zero,map_zero,zero_mul])
  apply tsum_congr
  intro b
  simp only [coeff_C_mul,coeff_expand_mul,map_mul,mul_assoc]
variable (t : Data l q I G) (i : J → I) (a : J → ℕ) (ha : ∀ j, 0 < a j)
omit [Algebra K ℂ] in
theorem vert (j : J) (x : K × K) (d : ℕ) (h : vertex t (i j) x d) :
    vertex (dilate t i a ha) j x d := by
  obtain ⟨hd,w,f,p,H⟩ := h
  refine ⟨hd,?_,f,p,?_⟩
  · rw [wt]
    exact (Polynomial.expand_ne_zero (ha j)).mpr w
  intro e he we ne
  rw [wt] at we
  exact H e he ((Polynomial.expand_ne_zero (ha j)).mp we) ne
end II260
