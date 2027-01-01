import ArticleOne.BPigeon
noncomputable section
namespace I6B
open ArticleI ArticleI.Manuscript I4Base
open scoped Classical
variable {I J : Type} [Fintype J] {m L : ℕ} {α r : K}

theorem lift_sum (hm : 0 < m) (hr : r^m = α) (a : ℕ → K) (x : ℂ)
    (h : HasSum (term (PowerSeries.mk a) (embed α)) x) :
    HasSum (term (PowerSeries.mk (liftSeq m a)) (embed r)) x := by
  have inj : Function.Injective (fun n : ℕ => m*n) := fun _ _ e =>
    Nat.eq_of_mul_eq_mul_left hm e
  apply (inj.hasSum_iff ?_).mp
  · apply h.congr
    intro n
    simp [Function.comp,term,liftSeq,Nat.mul_div_cancel_left _ hm,← hr,pow_mul]
  intro n hn
  have nd : ¬ m ∣ n := fun ⟨k,e⟩ => hn ⟨k,e.symm⟩
  simp [term,liftSeq,nd]

theorem band_values (hm : 0 < m) (ha : InDisc α) (hl : 0 < L)
    (hr : r^m = α) (a : I → ℕ → K) (v : J → ℕ → K)
    (x : I → ℂ) (y : J → ℂ)
    (vx : Values (fun i => PowerSeries.mk (a i)) α x)
    (vy : Values (fun j => PowerSeries.mk (v j)) r y)
    (A : I → J → K) (B : I → Polynomial K)
    (rep : ∀ i, Represents (PowerSeries.mk (fun n => liftSeq m (a i) n -
      ∑ j, A i j * v j n)) (B i) (den L)) (i : I) :
    x i = embed ((B i).eval r / (1-r^L)) + ∑ j, embed (A i j)*y j := by
  have nz := q_nonzero (root_disc hm ha hr) hl
  have rv : RegularValue _ r ((B i).eval r / (1-r^L)) :=
    ⟨_,_,rep i,by simpa [den] using nz,by simp [den,div_mul_cancel₀ _ nz]⟩
  apply sub_eq_iff_eq_add.mp
  apply regularSum rv
  apply ((lift_sum hm hr (a i) (x i) (vx i)).sub (linearSum vy (A i))).congr
  intro n
  simp [term,PowerSeries.smul_eq_C_mul,PowerSeries.coeff_C_mul,sub_mul,Finset.sum_mul]
end I6B
