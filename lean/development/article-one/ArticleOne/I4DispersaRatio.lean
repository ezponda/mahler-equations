import ArticleOne.I4DispersaWindow
import ArticleOne.I4DispersaException
noncomputable section
namespace I4Dispersa
open Finset
open MvPowerSeries
variable {σ k : Type} [DecidableEq σ] [Fintype σ] [Field k]
theorem polyOfBound (P : σ → ℕ) (hP : ∀ i, 1 < P i) (F : MvPowerSeries σ k)
    {x : ℝ} (h : Bounded (weight P) x F) : ∃ G : MvPolynomial σ k, F = G := by
  classical
  let t := Finsupp.equivFunOnFinite.symm (fun i => ⌈x / Real.log (P i)⌉₊)
  refine ⟨truncFinset k (Finset.Iic t) F, ?_⟩
  apply MvPowerSeries.ext
  intro a
  rw [MvPolynomial.coeff_coe,coeff_truncFinset]
  split
  · rfl
  · rename_i hn
    by_contra ha
    apply hn
    apply Finset.mem_Iic.mpr
    intro i
    have pos (j) : 0 < Real.log (P j) := Real.log_pos (by exact_mod_cast hP j)
    have le : weight P a ≤ x := le_of_not_gt fun gt => ha (h a gt)
    have term : (a i : ℝ) * Real.log (P i) ≤ x :=
      le_trans (Finset.single_le_sum (f := fun j => (a j : ℝ) * Real.log (P j))
        (fun j _ => mul_nonneg (by positivity) (pos j).le) (mem_univ i)) le
    have bd := ((le_div_iff₀ (pos i)).mpr term).trans (Nat.le_ceil _)
    change a i ≤ ⌈x / Real.log (P i)⌉₊
    exact_mod_cast bd

abbrev Pair (σ : Type) := (σ →₀ ℕ) × (σ →₀ ℕ)
def Inside (P : σ → ℕ) (F : MvPowerSeries σ k) (q : ℕ) (U L : ℝ) (x : Pair σ) :=
  (∀ i, x.1 i < q) ∧ U ≤ weight P (x.1 + q • x.2) ∧
  weight P (x.1 + q • x.2) ≤ L ∧ coeff (x.1 + q • x.2) F ≠ 0

theorem active (P : σ → ℕ) (hP : ∀ i, 1 < P i) (p : ℕ) [ExpChar k p]
    (hp : p ≠ 0) (n : ℕ) (D : MvPolynomial σ k) (hd : D ≠ 0)
    (F : MvPowerSeries σ k) {b : ℕ} (hb : b < p^n)
    (num : Box ((D : MvPowerSeries σ k)*F) b)
    {U L : ℝ} (high : ∀ r, (∀ i : σ, (r : σ →₀ ℕ) i ≤ b) → weight P r < U)
    (x : Pair σ) (hx : Inside P F (p^n) U L x) :
    ∀ t, ¬ Bounded (weight P) t (slice F (p^n) x.1) := by
  intro t h
  obtain ⟨G,eq⟩ := polyOfBound P hP _ h
  have nz : coeff x.2 (slice F (p^n) x.1) ≠ 0 := hx.2.2.2
  rw [eq,MvPolynomial.coeff_coe] at nz
  have hg : G ≠ 0 := by intro e; simp [e] at nz
  have ex := exception p hp n x.1 hx.1 D G F hd hg eq hb num
  have z : x.2 = 0 := by
    ext i
    have le := MvPolynomial.monomial_le_degreeOf i (MvPolynomial.mem_support_iff.mpr nz)
    rw [(ex i).1] at le
    exact Nat.eq_zero_of_le_zero le
  have lower := hx.2.1
  rw [z,smul_zero,add_zero] at lower
  exact lower.not_gt (high _ fun i => (ex i).2)
theorem ratio (P : σ → ℕ) (hP : ∀ i, 1 < P i)
    {M U L : ℝ} (hm : 0 ≤ M) (hM : ∀ i, Real.log (P i) ≤ M)
    (p : ℕ) [ExpChar k p] (hp : p ≠ 0) (n : ℕ)
    (D : MvPolynomial σ k) (F : MvPowerSeries σ k) (hd : D.coeff 0 = 1)
    {b : ℕ} (hb : b < p^n) (d : Box (D : MvPowerSeries σ k) b)
    (f : Box ((D : MvPowerSeries σ k)*F) b)
    (high : ∀ r, (∀ i : σ, (r : σ →₀ ℕ) i ≤ b) → weight P r < U)
    (J : ℕ) (room : ∀ r : σ →₀ ℕ, (∀ i, r i < p^n) → ∃ y : ℝ, 0 ≤ y ∧
      U ≤ weight P r + (↑(p^n : ℕ) : ℝ) * y ∧
      weight P r + (↑(p^n : ℕ) : ℝ) * (y + J * (Fintype.card σ * (b : ℝ) * M)) ≤ L)
    (A B : Finset (Pair σ)) (full : ∀ x, Inside P F (p^n) U L x → x ∈ A)
    (short : ∀ x ∈ B, Inside P F (p^n) U L x)
    (gap : Set.InjOn Prod.fst (B : Set (Pair σ))) : B.card * J ≤ A.card := by
  classical
  have get (x : B) : ∃ a : Fin J → (σ →₀ ℕ), Function.Injective a ∧
      ∀ i, (x.val.1,a i) ∈ A := by
    have hx := short x x.property
    have inf := active P hP p hp n D (by intro h; simp [h] at hd) F hb f high x hx
    obtain ⟨y,hy,lo,hi⟩ := room _ hx.1
    obtain ⟨a,inj,ha⟩ := manyCartier P (fun i => (hP i).le) hm hM hy p hp n x.val.1
      hx.1 D F (by rw [MvPolynomial.coeff_coe]; exact hd) d f inf J
    refine ⟨a,inj,fun i => full _ ⟨hx.1,?_,?_,(ha i).2.2⟩⟩
    · simp only [weight_shift]
      exact lo.trans (by gcongr; exact (ha i).1.le)
    · simp only [weight_shift]
      exact le_trans (by gcongr; exact (ha i).2.1) hi
  choose a inj mem using get
  let g : B × Fin J → A := fun x => ⟨(x.1.val.1,a x.1 x.2),mem x.1 x.2⟩
  have ig : Function.Injective g := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have e : (x.val.1,a x i) = (y.val.1,a y j) := congrArg Subtype.val he
    have xy : x = y := Subtype.ext (gap x.property y.property (Prod.mk.inj e).1)
    subst y
    rw [inj x (congrArg Prod.snd e)]
  simpa using Fintype.card_le_of_injective g ig
theorem shortGap (P : σ → ℕ) (hP : ∀ i, 1 ≤ P i) (q : ℕ) (hq : 0 < q)
    (B : Finset (Pair σ)) {T δ u v : ℝ} (width : v-u < q*δ)
    (gap : ∀ a b, weight P a ≤ T → weight P b ≤ T → a ≠ b →
      δ ≤ |weight P a - weight P b|)
    (h : ∀ x ∈ B, u ≤ weight P (x.1 + q • x.2) ∧
        weight P (x.1 + q • x.2) ≤ v ∧ weight P (x.1 + q • x.2) ≤ q*T) :
    Set.InjOn Prod.fst (B : Set (Pair σ)) := by
  rintro ⟨r,a⟩ ha ⟨s,b⟩ hb (e : r = s)
  subst s
  have x := h _ ha
  have y := h _ hb
  simp only [weight_shift] at x y
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have small : weight P a ≤ T := le_of_mul_le_mul_left
    (by linarith [weight_nn P hP r] : (q : ℝ) * weight P a ≤ q*T) pos
  have tiny : weight P b ≤ T := le_of_mul_le_mul_left
    (by linarith [weight_nn P hP r] : (q : ℝ) * weight P b ≤ q*T) pos
  by_cases eq : a = b
  · rw [eq]
  have sep := mul_le_mul_of_nonneg_left (gap a b small tiny eq) pos.le
  rcases le_total (weight P a) (weight P b) with le | le
  · rw [abs_of_nonpos (sub_nonpos.mpr le)] at sep
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr le)] at sep
    linarith
end I4Dispersa
