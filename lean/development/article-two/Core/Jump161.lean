import Core.Main159
import Core.Tri121

namespace II161
open II150 II119 II159 WittVector
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {s : Columns l j G} {i : Fin s.count}
    {A : Type} [CommRing A] [CharP A l]

omit [CharP A l] in
private theorem diff {T : Type} [Fintype T] (n : ℕ) (c : WittVector l A)
    (b u v : T → WittVector l A) (h : ∀ t k, k < n → (u t).coeff k = (v t).coeff k) :
    (c + ∑ t, b t * u t).coeff n - (c + ∑ t, b t * v t).coeff n =
    ∑ t, ghostComponent n (b t) * ((u t).coeff n - (v t).coeff n) := by
  have he (t) : II121.low n (u t) = II121.low n (v t) := by
    ext k
    simp only [II121.low,coeff_mk]
    split
    · exact h t k ‹_›
    · rfl
  have eq : truncate n (∑ t, b t * u t) = truncate n (∑ t, b t * v t) := by
    simp only [map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [← II121.truncLow n (u t),he,II121.truncLow]
  have hl : II121.low n (∑ t, b t * u t) = II121.low n (∑ t, b t * v t) := by
    ext k
    simp only [II121.low,coeff_mk]
    split
    · simpa only [coeff_truncate] using congrArg (fun x => TruncatedWittVector.coeff ⟨k,‹_›⟩ x) eq
    · rfl
  rw [II121.add,II121.add n c (∑ t, b t * v t),hl,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub,II121.row n b u,II121.row n b v]
  simp only [he,add_sub_add_right_eq_sub,Finset.sum_sub_distrib,mul_sub]

theorem jump (r : II159.Row l j s i) (f : PowerSeries (base l j) →+* WittVector l A)
    (y z : Fin s.dim → A) (n : ℕ)
    (low : ∀ b k, k < n → (vec s y b).coeff k = (vec s z b).coeff k) :
    (r.run f y).coeff n - (r.run f z).coeff n =
    ∑ e : r.A, if r.branch e = 1 ∨ r.branch e = l then
      (f (PowerSeries.expand (s.site i) (s.pos i).ne'
        (r.pol e : PowerSeries (base l j)))).coeff 0 ^ (l^n) *
      (if r.branch e = l then (vec s y (r.wire e)).coeff n ^ l - (vec s z (r.wire e)).coeff n ^ l
        else (vec s y (r.wire e)).coeff n - (vec s z (r.wire e)).coeff n) else 0 := by
  let c := f (PowerSeries.expand (s.site i) (s.pos i).ne' r.seed)
  let b (e : r.A) := (scale l (r.branch e) : WittVector l A) *
    f (PowerSeries.expand (s.site i) (s.pos i).ne' (r.pol e : PowerSeries (base l j)))
  let u (w : Fin s.dim → A) (e : r.A) := if r.branch e = l then
    WittVector.frobenius (vec s w (r.wire e)) else vec s w (r.wire e)
  have he (e : r.A) (k : ℕ) (hk : k < n) : (u y e).coeff k = (u z e).coeff k := by
    unfold u
    split <;> simp only [coeff_frobenius_charP,low _ k hk]
  refine (diff n c b (u y) (u z) he).trans ?_
  apply Finset.sum_congr rfl
  intro e _
  simp only [b,map_mul,map_natCast,II121.reduced,scale]
  by_cases h : r.branch e = 1 ∨ r.branch e = l
  · rw [ite_eq_left h,ite_eq_left h,Nat.cast_one,one_mul]
    unfold u
    split <;> simp [*,coeff_frobenius_charP]
  · rw [ite_eq_right h,ite_eq_right h,CharP.cast_eq_zero,zero_mul,zero_mul]

end II161
