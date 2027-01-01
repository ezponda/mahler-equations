import ArticleOne.I4DispersaOrder
import Mathlib.RingTheory.MvPowerSeries.Expand
noncomputable section
namespace I4Dispersa
open Finset
open MvPowerSeries Finset.HasAntidiagonal
variable {σ k : Type} [DecidableEq σ] [Field k]
theorem extract (q : ℕ) (hq : q ≠ 0) (r : σ →₀ ℕ) (hr : ∀ i, r i < q)
    (D F : MvPowerSeries σ k) :
    D * slice F q r = slice (expand q hq D * F) q r := by
  classical
  apply MvPowerSeries.ext
  intro a
  change coeff a _ = coeff (r + q • a) (expand q hq D * F)
  rw [coeff_mul, coeff_mul]
  let f : ((σ →₀ ℕ) × (σ →₀ ℕ)) → ((σ →₀ ℕ) × (σ →₀ ℕ)) :=
    fun p => (q • p.1, r + q • p.2)
  have inj : Function.Injective (fun b : σ →₀ ℕ => q • b) := by
    intro b c e
    ext i
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq)
      (congrArg (fun t : σ →₀ ℕ => t i) e)
  have fi : Function.Injective f := by
    intro x y e
    exact Prod.ext (inj (congrArg Prod.fst e)) (inj (add_left_cancel (congrArg Prod.snd e)))
  let s := Finset.HasAntidiagonal.antidiagonal a
  have sub : s.image f ⊆ Finset.HasAntidiagonal.antidiagonal (r + q • a) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    change q • p.1 + (r + q • p.2) = _
    rw [add_left_comm, ← smul_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp]
  rw [← sum_subset sub, sum_image fi.injOn]
  · apply sum_congr rfl
    intro p _
    change _ = coeff (q • p.1) (expand q hq D) * coeff (r + q • p.2) F
    rw [coeff_expand_smul]
    rfl
  · intro p hp out
    by_cases h : coeff p.1 (expand q hq D) = 0
    · rw [h, zero_mul]
    obtain ⟨b,_,eb⟩ := support_expand_subset q hq D (show p.1 ∈ Function.support
      (expand q hq D) from h)
    have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    change q • b = p.1 at eb
    rw [← eb] at eq
    have le : b ≤ a := by
      intro i
      have ei := congrArg (fun t : σ →₀ ℕ => t i) eq
      simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at ei
      by_contra! hlt
      have hmul := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hmul
      have := hr i
      omega
    exfalso
    apply out
    refine mem_image.mpr ⟨(b,a-b),Finset.HasAntidiagonal.mem_antidiagonal.mpr
      (add_tsub_cancel_of_le le),Prod.ext eb ?_⟩
    change r + q • (a-b) = p.2
    apply add_left_cancel (a := q • b)
    rw [eq, add_left_comm, ← smul_add, add_tsub_cancel_of_le le]
theorem frobSlice (p : ℕ) [ExpChar k p] (hp : p ≠ 0) (n : ℕ)
    (r : σ →₀ ℕ) (hr : ∀ i, r i < p^n) (D F : MvPowerSeries σ k) :
    MvPowerSeries.map (iterateFrobenius k p n) D * slice F (p^n) r =
      slice ((D*F)*D^(p^n-1)) (p^n) r := by
  rw [extract _ (pow_ne_zero n hp) _ hr, ← map_expand, map_iterateFrobenius_expand p hp]
  congr 1
  rw [mul_right_comm D F, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr
    (pow_ne_zero n hp))]

def Box (F : MvPowerSeries σ k) (b : ℕ) :=
  ∀ a, coeff a F ≠ 0 → ∀ i, a i ≤ b

theorem boxMul {D F : MvPowerSeries σ k} {a b : ℕ} (d : Box D a) (f : Box F b) :
    Box (D*F) (a+b) := by
  intro t ht i
  rw [coeff_mul] at ht
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero ht
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hx, Finsupp.add_apply]
  exact Nat.add_le_add (d _ (left_ne_zero_of_mul h) i) (f _ (right_ne_zero_of_mul h) i)

theorem boxPow {D : MvPowerSeries σ k} {b : ℕ} (d : Box D b) (n : ℕ) :
    Box (D^n) (n*b) := by
  induction n with
  | zero =>
    intro t ht i
    by_cases h : t = 0
    · simp [h]
    · simp [coeff_one,h] at ht
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact boxMul ih d

theorem sliceBox (p : ℕ) [ExpChar k p] (hp : p ≠ 0) (n : ℕ)
    (r : σ →₀ ℕ) (hr : ∀ i, r i < p^n) (D F : MvPowerSeries σ k)
    {b : ℕ} (d : Box D b) (f : Box (D*F) b) :
    Box (MvPowerSeries.map (iterateFrobenius k p n) D * slice F (p^n) r) b := by
  rw [frobSlice p hp n r hr]
  intro a ha i
  have h := boxMul f (boxPow d (p^n-1)) (r + p^n • a) ha i
  rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, add_comm b,
    ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero n hp))] at h
  exact Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans h)
    (Nat.pos_of_ne_zero (pow_ne_zero n hp))
theorem manyCartier [Fintype σ] (P : σ → ℕ) (hP : ∀ i, 1 ≤ P i)
    {M y : ℝ} (hm : 0 ≤ M) (hM : ∀ i, Real.log (P i) ≤ M) (hy : 0 ≤ y)
    (p : ℕ) [ExpChar k p] (hp : p ≠ 0) (n : ℕ)
    (r : σ →₀ ℕ) (hr : ∀ i, r i < p^n) (D F : MvPowerSeries σ k)
    (hd : coeff 0 D = 1) {b : ℕ} (d : Box D b) (f : Box (D*F) b)
    (inf : ∀ x, ¬ Bounded (weight P) x (slice F (p^n) r)) (J : ℕ) :
    ∃ a : Fin J → (σ →₀ ℕ), Function.Injective a ∧ ∀ i,
      y < weight P (a i) ∧ weight P (a i) ≤ y + J * (Fintype.card σ * (b : ℝ) * M) ∧
      coeff (r + p^n • a i) F ≠ 0 := by
  let E := MvPowerSeries.map (iterateFrobenius k p n) D
  have he : E ≠ 0 := by
    intro e
    have := congrArg (coeff 0) e
    simp [E,coeff_map,hd] at this
  have de : Box E b := by
    intro a ha
    apply d
    intro e
    exact ha (by simp [E,coeff_map,e])
  exact many P hP E F _ r he hy (by positivity) (boxBound P hm hM E b de)
    (boxBound P hm hM _ b (sliceBox p hp n r hr D F d f)) inf J
end I4Dispersa
