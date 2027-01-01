import Mathlib

/-!
# Lemma `thincomp` (9.10): observations and compressed multiplication, abstract form

Article I-R9, Section `thinranksec` (`paper/thin.tex`).

* `ob C α A = (Σ_{n ∈ C c} [z^n]A α^n)_c`, a linear map `K⟦z⟧ → K^𝔆` for classes
  `C : ι → Finset ℕ` (the printed packets `𝒞 ∈ 𝔆`).
* `Tmap α F R τ`, the level-free map `T̃` of the proof of `thincomp`(i):
  `(T̃ξ)_{𝒞'} = Σ_{e < R} [z^e]F α^e ξ_{𝒞(e,𝒞')}`, where `τ e 𝒞' = some 𝒞(e,𝒞')` when the
  packet `𝒞(e,𝒞')` exists and `none` otherwise.
* `ob_mul`: `ob(F A) = T̃(ob A)`, from the printed claim (hypothesis `hτ`: for `e` in the support of
  `F` and `n` in the support `𝒫_l` of `A`, `n + e ∈ 𝒞'` iff `n ∈ 𝒞(e,𝒞')`), the range bound `R`
  (`= 2JH`: classes lie below `R`, supports are only controlled below `R`) and `hτR`
  (`n' + e < R` for `n' ∈ 𝒞(e,𝒞') ∩ 𝒫_l`, shown in the printed proof).
* `ob_ne_zero`: the last step of `thincomp`(iii): if `w` is the only index of its class with a
  nonzero coefficient, then `⟨Φ⟩_𝒞 = [z^w]Φ α^w ≠ 0`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open PowerSeries Finset

variable {K : Type*} [Field K] {ι : Type*}

/-- The observation `ob(A) = (⟨A⟩_𝒞)_{𝒞}`. -/
noncomputable def ob (C : ι → Finset ℕ) (α : K) : K⟦X⟧ →ₗ[K] (ι → K) :=
  LinearMap.pi fun c => ∑ n ∈ C c, α ^ n • PowerSeries.coeff n

theorem ob_apply (C : ι → Finset ℕ) (α : K) (A : K⟦X⟧) (c : ι) :
    ob C α A c = ∑ n ∈ C c, α ^ n * PowerSeries.coeff n A := by
  simp [ob]

/-- The level-free map `T̃` of the proof of Lemma `thincomp`(i). -/
noncomputable def Tmap (α : K) (F : K⟦X⟧) (R : ℕ) (τ : ℕ → ι → Option ι) :
    (ι → K) →ₗ[K] (ι → K) :=
  LinearMap.pi fun c' => ∑ e ∈ range R,
    (PowerSeries.coeff e F * α ^ e) • (τ e c').elim 0 (fun c => LinearMap.proj c)

theorem Tmap_apply (α : K) (F : K⟦X⟧) (R : ℕ) (τ : ℕ → ι → Option ι) (ξ : ι → K) (c' : ι) :
    Tmap α F R τ ξ c' = ∑ e ∈ range R, PowerSeries.coeff e F * α ^ e * (τ e c').elim 0 ξ := by
  simp only [Tmap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun e _ => ?_
  cases τ e c' <;> simp

/-- **Lemma `thincomp`(i), the identity `ob(F A) = T̃ ob(A)`**, from the printed claim. -/
theorem ob_mul (C : ι → Finset ℕ) (α : K) {R : ℕ} (hC : ∀ c, ∀ n ∈ C c, n < R) (F A : K⟦X⟧)
    (EF PA : Set ℕ) (hF : ∀ e < R, PowerSeries.coeff e F ≠ 0 → e ∈ EF)
    (hA : ∀ n < R, PowerSeries.coeff n A ≠ 0 → n ∈ PA) (τ : ℕ → ι → Option ι)
    (hτ : ∀ e ∈ EF, ∀ c', ∀ n ∈ PA, e + n < R →
      (e + n ∈ C c' ↔ ∃ c, τ e c' = some c ∧ n ∈ C c))
    (hτR : ∀ e ∈ EF, ∀ c' c, τ e c' = some c → ∀ n ∈ C c, n ∈ PA → e + n < R) :
    ob C α (F * A) = Tmap α F R τ (ob C α A) := by
  classical
  funext c'
  rw [ob_apply, Tmap_apply]
  set g : ℕ → ℕ → K := fun e n =>
    PowerSeries.coeff e F * PowerSeries.coeff n A * α ^ (e + n) with hg
  have h1 : ∀ m ∈ C c', α ^ m * PowerSeries.coeff m (F * A) =
      ∑ p ∈ antidiagonal m, g p.1 p.2 := by
    intro m _
    rw [PowerSeries.coeff_mul, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [hg]
    rw [hp]
    ring
  have hdisj : ((C c' : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => antidiagonal m) := by
    intro m _ m' _ hmm'
    exact Finset.disjoint_left.mpr fun p hp hp' =>
      hmm' ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm.trans
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp'))
  have hset : (C c').biUnion (fun m => antidiagonal m) =
      (range R ×ˢ range R).filter (fun p => p.1 + p.2 ∈ C c') := by
    ext p
    simp only [mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, mem_filter, mem_product,
      mem_range]
    constructor
    · rintro ⟨m, hm, hpm⟩
      have := hC c' m hm
      rw [← hpm] at hm this
      exact ⟨⟨by omega, by omega⟩, hm⟩
    · rintro ⟨-, h⟩
      exact ⟨_, h, rfl⟩
  have hL : ∑ m ∈ C c', α ^ m * PowerSeries.coeff m (F * A) =
      ∑ e ∈ range R, ∑ n ∈ range R, if e + n ∈ C c' then g e n else 0 := by
    rw [sum_congr rfl h1, ← sum_biUnion hdisj, hset, sum_filter, sum_product]
  rw [hL]
  refine sum_congr rfl fun e he => ?_
  rw [mem_range] at he
  by_cases hFe : PowerSeries.coeff e F = 0
  · rw [hFe, zero_mul, zero_mul]
    refine sum_eq_zero fun n _ => ?_
    simp [hg, hFe]
  have heF : e ∈ EF := hF e he hFe
  rcases hτe : τ e c' with _ | c
  · rw [Option.elim_none, mul_zero]
    refine sum_eq_zero fun n hn => ?_
    rw [mem_range] at hn
    by_cases h : e + n ∈ C c'
    · rw [ite_eq_left h]
      by_cases hAn : PowerSeries.coeff n A = 0
      · simp [hg, hAn]
      · exfalso
        obtain ⟨c, hc, -⟩ := (hτ e heF c' n (hA n hn hAn) (hC c' _ h)).mp h
        rw [hτe] at hc
        exact Option.some_ne_none c hc.symm
    · rw [ite_eq_right h]
  · rw [Option.elim_some, ob_apply]
    have hswap : ∀ n ∈ range R, (if e + n ∈ C c' then g e n else 0) =
        if n ∈ C c then g e n else 0 := by
      intro n hn
      rw [mem_range] at hn
      by_cases hAn : PowerSeries.coeff n A = 0
      · simp [hg, hAn]
      have hnP : n ∈ PA := hA n hn hAn
      by_cases h2 : n ∈ C c
      · have h1' : e + n ∈ C c' :=
          (hτ e heF c' n hnP (hτR e heF c' c hτe n h2 hnP)).mpr ⟨c, hτe, h2⟩
        rw [ite_eq_left h1', ite_eq_left h2]
      · have h1' : e + n ∉ C c' := by
          intro h
          obtain ⟨c₁, hc₁, hn₁⟩ := (hτ e heF c' n hnP (hC c' _ h)).mp h
          rw [hτe, Option.some_inj] at hc₁
          exact h2 (hc₁ ▸ hn₁)
        rw [ite_eq_right h1', ite_eq_right h2]
    rw [sum_congr rfl hswap, ← sum_filter]
    have hfil : (range R).filter (fun n => n ∈ C c) = C c := by
      ext n
      simp only [mem_filter, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨hC c n h, h⟩⟩
    rw [hfil, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    simp only [hg, pow_add]
    ring

/-- **Last step of Lemma `thincomp`(iii)**: if `w ∈ 𝒞` is the only index of `𝒞` at which `Φ` has
a nonzero coefficient and `α ≠ 0`, then `ob(Φ) ≠ 0`. -/
theorem ob_ne_zero (C : ι → Finset ℕ) {α : K} (hα : α ≠ 0) (Φ : K⟦X⟧) {c : ι} {w : ℕ}
    (hw : w ∈ C c) (hΦw : PowerSeries.coeff w Φ ≠ 0)
    (hiso : ∀ n ∈ C c, n ≠ w → PowerSeries.coeff n Φ = 0) : ob C α Φ ≠ 0 := by
  intro h
  have h0 := congrFun h c
  rw [ob_apply, Finset.sum_eq_single w (fun n hn hnw => by rw [hiso n hn hnw, mul_zero])
    (fun hw' => absurd hw hw')] at h0
  exact mul_ne_zero (pow_ne_zero _ hα) hΦw h0

end CandidateI.Thin.Comp
