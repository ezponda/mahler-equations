import CandidateI.Thin.CompTwist
import CandidateI.Thin.Packets

/-!
# Lemma `thincomp`(iii): supports and independence from the order bound

Article I-R9, Section `thinplan` (paragraph on tails) and proof of Lemma `thincomp`(iii)
(`paper/thin.tex`).

* `SuppOn R S F`: through degree `< R` the coefficients of `F` lie on `S`; `suppSub R S` is the
  subspace of such series; `suppOn_mul` (on `S₁ + S₂`), `suppOn_pow` and `suppOn_prod` (on the
  sums `Sums A L` of at most `L` members), `suppOn_rescale`.
* `sums_zero_or_ge`: a sum of members `≥ D` is `0` or `≥ D` (the shifts `e = 0` or `e ≥ B`).
* `ob_indep_order`: **the independence step of (iii)**. Let `mono` be a finite family of series
  (printed: the monomials `z^j (y°)^ν ∏(F_i − F_1)^{λ_i}` of degree `≤ H` in `z` and `≤ 2d` in the
  others) such that every nontrivial combination has a nonzero coefficient at some `w ≤ J₀`
  (the order bound, printed from Theorem `fixedorder`: `ord₀ < JH`), whose coefficients below `R`
  lie on a set `𝒬^cl` contained in `𝒫` and meeting each packet at most once (Lemma
  `thinpack`(iii)). Then series given by linearly independent rows of coefficients in the `mono`
  have linearly independent observations.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries Finset

variable {K : Type*} [Field K] {ι : Type*}

/-- Through degree `< R` the coefficients of `F` lie on `S`. -/
def SuppOn (R : ℕ) (S : Set ℕ) (F : K⟦X⟧) : Prop :=
  ∀ n < R, PowerSeries.coeff n F ≠ 0 → n ∈ S

theorem suppOn_mono {R : ℕ} {S S' : Set ℕ} (h : S ⊆ S') {F : K⟦X⟧} (hF : SuppOn R S F) :
    SuppOn R S' F := fun n hn h0 => h (hF n hn h0)

theorem suppOn_mul {R : ℕ} {S1 S2 : Set ℕ} {F G : K⟦X⟧} (hF : SuppOn R S1 F)
    (hG : SuppOn R S2 G) : SuppOn R (Set.image2 (· + ·) S1 S2) (F * G) := by
  intro n hn h
  rw [PowerSeries.coeff_mul] at h
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact ⟨p.1, hF p.1 (by omega) (left_ne_zero_of_mul hp0), p.2,
    hG p.2 (by omega) (right_ne_zero_of_mul hp0), hp'⟩

theorem suppOn_X_pow (R j : ℕ) : SuppOn (K := K) R {j} (X ^ j) := by
  intro n _ h
  rw [PowerSeries.coeff_X_pow] at h
  by_contra h'
  exact h (ite_eq_right_iff.mpr fun h'' => absurd h'' h')

theorem suppOn_rescale {R : ℕ} {S : Set ℕ} (ζ : K) {F : K⟦X⟧} (hF : SuppOn R S F) :
    SuppOn R S (rescale ζ F) := by
  intro n hn h
  rw [coeff_rescale] at h
  exact hF n hn (right_ne_zero_of_mul h)

/-- The series with coefficients below `R` on `S`. -/
def suppSub (R : ℕ) (S : Set ℕ) : Submodule K K⟦X⟧ where
  carrier := {F | SuppOn R S F}
  add_mem' := by
    intro F G hF hG n hn h
    by_contra hS
    have h1 : PowerSeries.coeff n F = 0 := by
      by_contra h1
      exact hS (hF n hn h1)
    have h2 : PowerSeries.coeff n G = 0 := by
      by_contra h2
      exact hS (hG n hn h2)
    rw [map_add, h1, h2, add_zero] at h
    exact h rfl
  zero_mem' := by
    intro n _ h
    exact absurd (map_zero (PowerSeries.coeff n)) h
  smul_mem' := by
    intro c F hF n hn h
    rw [map_smul, smul_eq_mul] at h
    exact hF n hn (right_ne_zero_of_mul h)

theorem mem_suppSub {R : ℕ} {S : Set ℕ} {F : K⟦X⟧} : F ∈ suppSub R S ↔ SuppOn R S F :=
  Iff.rfl

theorem sums_add {A : Set ℕ} {a b L L' : ℕ} (ha : a ∈ Sums A L) (hb : b ∈ Sums A L') :
    a + b ∈ Sums A (L + L') := by
  obtain ⟨l, hl, hlA, rfl⟩ := ha
  obtain ⟨l', hl', hlA', rfl⟩ := hb
  refine ⟨l ++ l', by rw [List.length_append]; omega, fun m hm => ?_, List.sum_append⟩
  rcases List.mem_append.mp hm with h | h
  · exact hlA m h
  · exact hlA' m h

theorem sums_zero (A : Set ℕ) (L : ℕ) : 0 ∈ Sums A L := ⟨[], by simp, by simp, rfl⟩

theorem sums_one {A : Set ℕ} {a : ℕ} (ha : a ∈ A) : a ∈ Sums A 1 :=
  ⟨[a], by simp, by simpa using ha, by simp⟩

theorem sums_mono_len {A : Set ℕ} {L L' : ℕ} (h : L ≤ L') : Sums A L ⊆ Sums A L' := by
  rintro n ⟨l, hl, hlA, rfl⟩
  exact ⟨l, hl.trans h, hlA, rfl⟩

theorem sums_zero_or_ge {A : Set ℕ} {D : ℝ} (hA : ∀ a ∈ A, D ≤ a) {L n : ℕ}
    (hn : n ∈ Sums A L) : n = 0 ∨ D ≤ n := by
  obtain ⟨l, _, hlA, rfl⟩ := hn
  cases l with
  | nil => exact Or.inl rfl
  | cons a l =>
    refine Or.inr ((hA a (hlA a (by simp))).trans ?_)
    rw [List.sum_cons]
    exact_mod_cast Nat.le_add_right a l.sum

theorem suppOn_one (R : ℕ) (A : Set ℕ) (L : ℕ) : SuppOn (K := K) R (Sums A L) 1 := by
  intro n _ h
  have : n = 0 := by
    by_contra h0
    exact h (by rw [PowerSeries.coeff_one]; exact ite_eq_right_iff.mpr fun h' => absurd h' h0)
  rw [this]
  exact sums_zero A L

theorem suppOn_pow {R : ℕ} {A : Set ℕ} {f : K⟦X⟧} (hf : SuppOn R A f) (m : ℕ) :
    SuppOn R (Sums A m) (f ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact suppOn_one R A 0
  | succ m ih =>
    rw [pow_succ]
    refine suppOn_mono ?_ (suppOn_mul ih hf)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact sums_add ha (sums_one hb)

theorem suppOn_prod {R : ℕ} {A : Set ℕ} {ι' : Type*} (s : Finset ι') (g : ι' → K⟦X⟧)
    (hg : ∀ i, SuppOn R A (g i)) (μ : ι' → ℕ) :
    SuppOn R (Sums A (∑ i ∈ s, μ i)) (∏ i ∈ s, g i ^ μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact suppOn_one R A 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine suppOn_mono ?_ (suppOn_mul (suppOn_pow (hg a) (μ a)) ih)
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sums_add hx hy

/-- **The independence step of Lemma `thincomp`(iii)**, from the order bound. -/
theorem ob_indep_order (C : ι → Finset ℕ) {α : K} (hα : α ≠ 0) (Pf : Set ℕ) {J0 : ℝ} {R : ℕ}
    (hJR : J0 < R) (hCR : ∀ c, ∀ n ∈ C c, n < R)
    (hcover : ∀ n ∈ Pf, (n : ℝ) ≤ J0 → ∃ c, n ∈ C c)
    {Mon B : Type*} [Fintype Mon] [Fintype B] (mono : Mon → K⟦X⟧)
    (hord : ∀ c : Mon → K, c ≠ 0 →
      ∃ w : ℕ, (w : ℝ) ≤ J0 ∧ PowerSeries.coeff w (∑ m, c m • mono m) ≠ 0)
    (Qcl : Set ℕ) (hcl : ∀ m, SuppOn R Qcl (mono m)) (hQ : ∀ n ∈ Qcl, n < R → n ∈ Pf)
    (hdist : ∀ c, ∀ a ∈ C c, ∀ b ∈ C c, a ∈ Qcl → b ∈ Qcl → a = b)
    (M : B → Mon → K) (hM : LinearIndependent K M) :
    LinearIndependent K (fun β => ob C α (∑ m, M β m • mono m)) := by
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  by_contra hne
  obtain ⟨β, hβ⟩ := not_forall.mp hne
  set c : Mon → K := ∑ β, g β • M β with hc
  have hc0 : c ≠ 0 := fun h0 => hβ (hM g h0 β)
  set Ψ : K⟦X⟧ := ∑ m, c m • mono m with hΨ
  have hΨ' : Ψ = ∑ β, g β • ∑ m, M β m • mono m := by
    rw [hΨ, hc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, Finset.sum_smul,
      mul_smul]
    exact Finset.sum_comm
  have hobΨ : ob C α Ψ = 0 := by
    rw [hΨ', map_sum]
    simp only [map_smul]
    exact hg
  have hsupp : SuppOn R Qcl Ψ := by
    rw [← mem_suppSub, hΨ]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (mem_suppSub.mpr (hcl m))
  obtain ⟨w, hwJ, hw⟩ := hord c hc0
  have hwR : w < R := by exact_mod_cast hwJ.trans_lt hJR
  have hwQ : w ∈ Qcl := hsupp w hwR hw
  obtain ⟨c0, hc0w⟩ := hcover w (hQ w hwQ hwR) hwJ
  refine ob_ne_zero C hα Ψ hc0w hw (fun n hn hnw => ?_) hobΨ
  by_contra hn0
  exact hnw (hdist c0 n hn w hc0w (hsupp n (hCR c0 n hn) hn0) hwQ)

end CandidateI.Thin.Comp
