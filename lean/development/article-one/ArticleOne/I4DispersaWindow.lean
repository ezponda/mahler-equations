import ArticleOne.I4DispersaCartier
noncomputable section
namespace I4Dispersa
open Finset
open MvPowerSeries
variable {σ k : Type} [DecidableEq σ] [Fintype σ] [Field k]
theorem weight_shift (P : σ → ℕ) (r a : σ →₀ ℕ) (q : ℕ) :
    weight P (r + q • a) = weight P r + q * weight P a := by
  rw [weight_add]
  simp [weight, Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem unboundedSlice (P : σ → ℕ) (F : MvPowerSeries σ k) (q : ℕ) (hq : 0 < q)
    (inf : ∀ x, ¬ Bounded (weight P) x F) :
    ∃ r : σ →₀ ℕ, (∀ i, r i < q) ∧ ∀ x, ¬ Bounded (weight P) x (slice F q r) := by
  classical
  by_contra! h
  let R (t : σ → Fin q) := Finsupp.equivFunOnFinite.symm (fun i => (t i).val)
  choose x hx using fun t => h (R t) (fun i => by simpa [R] using (t i).isLt)
  obtain ⟨B,hB⟩ := (Set.finite_range (fun t => weight P (R t) + q * x t)).bddAbove
  apply inf B
  intro a ha
  let t (i : σ) : Fin q := ⟨a i % q, Nat.mod_lt _ hq⟩
  let b := a.mapRange (fun n => n / q) (Nat.zero_div q)
  have e : a = R t + q • b := by
    ext i
    simpa [R,t,b,smul_eq_mul] using (Nat.mod_add_div (a i) q).symm
  rw [e,weight_shift] at ha
  rw [e]
  apply hx t b
  by_contra! le
  exact ha.not_ge ((add_le_add_right (mul_le_mul_of_nonneg_left le
    (Nat.cast_nonneg q)) _).trans (hB ⟨t,rfl⟩))

theorem window (P : σ → ℕ) (hP : ∀ i, 1 ≤ P i)
    {M U L : ℝ} (hm : 0 ≤ M) (hM : ∀ i, Real.log (P i) ≤ M)
    (p : ℕ) [ExpChar k p] (hp : p ≠ 0) (n : ℕ)
    (D F : MvPowerSeries σ k) (hd : coeff 0 D = 1) {b : ℕ}
    (d : Box D b) (f : Box (D*F) b)
    (inf : ∀ x, ¬ Bounded (weight P) x F) (J : ℕ)
    (room : ∀ r : σ →₀ ℕ, (∀ i, r i < p^n) → ∃ y : ℝ, 0 ≤ y ∧
      U ≤ weight P r + (↑(p^n : ℕ) : ℝ) * y ∧
      weight P r + (↑(p^n : ℕ) : ℝ) * (y + J * (Fintype.card σ * (b : ℝ) * M)) ≤ L) :
    ∃ r : σ →₀ ℕ, (∀ i, r i < p^n) ∧ ∃ a : Fin J → (σ →₀ ℕ),
      Function.Injective a ∧ ∀ i, U ≤ weight P (r + p^n • a i) ∧
        weight P (r + p^n • a i) ≤ L ∧ coeff (r + p^n • a i) F ≠ 0 := by
  obtain ⟨r,hr,h⟩ := unboundedSlice P F (p^n) (pow_pos (Nat.pos_of_ne_zero hp) n) inf
  obtain ⟨y,hy,lo,hi⟩ := room r hr
  obtain ⟨a,inj,ha⟩ := manyCartier P hP hm hM hy p hp n r hr D F hd d f h J
  refine ⟨r,hr,a,inj,fun i => ?_⟩
  rw [weight_shift]
  exact ⟨lo.trans (by gcongr; exact (ha i).1.le),
    le_trans (by gcongr; exact (ha i).2.1) hi,(ha i).2.2⟩
end I4Dispersa
