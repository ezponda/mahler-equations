import CandidateI.Thin.CompClasses
import CandidateI.Thin.ArithTransfer

/-!
# Lemma `thintransfer` (Article I-R9): the first packet with nonzero observation

Printed (thin.tex, proof of Lemma `thintransfer`, "The first packet"): `ob(U) ≠ 0`; let `𝒞_*`
be the first packet with `⟨U⟩_{𝒞_*} ≠ 0`, `n_0 = min 𝒞_*`, `k_* = max 𝒞_* < JH + G`. Through
degree `2JH` the coefficients of `U` lie on `𝒫`. Every index below `k_*` with `u_n ≠ 0` lies in
`𝒞_*` or in an earlier packet, whose observation vanishes, and `u_n = 0` for
`k_* < n ≤ k_* + G` by Lemma `thinpack`(i). Hence `δ_U = α^{-k_*}⟨U⟩_{𝒞_*} = α^{n_0-k_*} β`,
`β = Σ_{n ∈ 𝒞_*} u_n α^{n-n_0} ≠ 0`.

Here with LT2's objects: `ob (pk 𝒫 G J₀) α` (`Observe.lean`, one coordinate per element
`m ≤ J₀` of `𝒫`, the coordinate `m` read on the packet of `m`) and the packet property of
Lemma `thinpack`(i) in the form of `pk_props` (`hpack`: two elements of `𝒫` at distance `≤ G`
are at distance `< D`, and `2D ≤ G`). `first_packet` takes `n_0` the least coordinate with
nonzero observation; it is the least element of its packet, and `k_*` is the largest.

`beta_star`: `β_* = Q_U a_α^{g'} β` is an algebraic integer with house
`≤ (k_* + 1 - n_0) B_u e^{g' c_α}` when `g' ≥ k_* - n_0` (printed "`β_*` is a nonzero algebraic
integer with `log^+` of its house at most `ρG + g'c_α + O(M)`").
-/

set_option autoImplicit false
open Real Finset PowerSeries NumberField
open CandidateI.Thin.Comp

namespace CandidateI.Thin.Arith
noncomputable section
open scoped Classical

section Packets

variable {K : Type*} [Field K]

/-- The class of `c` in `𝒫`: the elements at distance `≤ G`. -/
def cls (Pf : Finset ℕ) (G : ℝ) (c : ℕ) : Finset ℕ := Pf.filter fun n => |(n : ℝ) - c| ≤ G

theorem mem_cls {Pf : Finset ℕ} {G : ℝ} {c n : ℕ} :
    n ∈ cls Pf G c ↔ n ∈ Pf ∧ |(n : ℝ) - c| ≤ G := by
  unfold cls
  exact mem_filter

theorem ob_eq_cls (Pf : Finset ℕ) (G J0 : ℝ) (α : K) (U : K⟦X⟧) (m : obsIdx Pf J0) :
    ob (pk Pf G J0) α U m = ∑ n ∈ cls Pf G m, α ^ n * coeff n U := by
  rw [ob_apply]
  congr 1

variable {Pf : Finset ℕ} {G D : ℝ}

theorem cls_lt (hpack : ∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D) {c n : ℕ}
    (hc : c ∈ Pf) (hn : n ∈ cls Pf G c) : |(n : ℝ) - c| < D := by
  obtain ⟨hnP, h⟩ := mem_cls.mp hn
  exact hpack n hnP c hc h

theorem cls_eq (hDG : 2 * D ≤ G)
    (hpack : ∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D) {a b : ℕ}
    (ha : a ∈ Pf) (hb : b ∈ Pf) (hab : |(a : ℝ) - b| ≤ G) : cls Pf G a = cls Pf G b := by
  have hab' := hpack a ha b hb hab
  ext n
  rw [mem_cls, mem_cls]
  constructor
  · rintro ⟨hn, h⟩
    have h1 := hpack n hn a ha h
    refine ⟨hn, ?_⟩
    have := abs_sub_le (n : ℝ) a b
    linarith
  · rintro ⟨hn, h⟩
    have h1 := hpack n hn b hb h
    refine ⟨hn, ?_⟩
    have := abs_sub_le (n : ℝ) b a
    rw [abs_sub_comm (b : ℝ) a] at this
    linarith

/-- **The first packet** (printed proof of Lemma `thintransfer`). -/
theorem first_packet (hG : 0 ≤ G) (hDG : 2 * D ≤ G)
    (hpack : ∀ a ∈ Pf, ∀ b ∈ Pf, |(a : ℝ) - b| ≤ G → |(a : ℝ) - b| < D) {J0 : ℝ} {α : K}
    (U : K⟦X⟧) {R : ℕ} (hsupp : ∀ n < R, coeff n U ≠ 0 → n ∈ Pf)
    (hrange : J0 + D + G < R) (hob : ob (pk Pf G J0) α U ≠ 0) :
    ∃ n0 kstar : ℕ, n0 ≤ kstar ∧ (n0 : ℝ) ≤ J0 ∧ (kstar : ℝ) - n0 < D ∧ (kstar : ℝ) < R ∧
      (∀ n, kstar < n → (n : ℝ) ≤ kstar + G → coeff n U = 0) ∧
      α ^ n0 * (∑ n ∈ Ico n0 (kstar + 1), coeff n U * α ^ (n - n0)) =
        ∑ n ∈ range (kstar + 1), coeff n U * α ^ n ∧
      ∑ n ∈ Ico n0 (kstar + 1), coeff n U * α ^ (n - n0) ≠ 0 := by
  set obs : ℕ → K := fun m => ∑ n ∈ cls Pf G m, α ^ n * coeff n U with hobs
  obtain ⟨c, hc⟩ : ∃ c, ob (pk Pf G J0) α U c ≠ 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hob
    exact ⟨c, hc⟩
  rw [ob_eq_cls] at hc
  set S := (obsIdx Pf J0).filter fun m => obs m ≠ 0 with hS
  have hcS : (c : ℕ) ∈ S := mem_filter.mpr ⟨c.2, hc⟩
  have hSne : S.Nonempty := ⟨_, hcS⟩
  set n0 := S.min' hSne with hn0
  have hn0S : n0 ∈ S := min'_mem S hSne
  have hn0P : n0 ∈ Pf := (mem_filter.mp (mem_filter.mp hn0S).1).1
  have hn0J : (n0 : ℝ) ≤ J0 := (mem_filter.mp (mem_filter.mp hn0S).1).2
  have hn0obs : obs n0 ≠ 0 := (mem_filter.mp hn0S).2
  have hmin : ∀ m ∈ Pf, m < n0 → obs m = 0 := by
    intro m hm hlt
    by_contra h
    have hmS : m ∈ S := by
      refine mem_filter.mpr ⟨?_, h⟩
      unfold obsIdx
      refine mem_filter.mpr ⟨hm, ?_⟩
      have : (m : ℝ) < n0 := by exact_mod_cast hlt
      linarith
    have := min'_le S m hmS
    omega
  have hDpos : 0 < D := by
    have := hpack n0 hn0P n0 hn0P (by simpa using hG)
    simpa using this
  have hDG' : D ≤ G := by linarith
  -- (A) nothing of `𝒫` within `G` below `n_0`
  have hA : ∀ m ∈ Pf, m < n0 → G < (n0 : ℝ) - m := by
    intro m hm hlt
    by_contra h
    have h := not_lt.mp h
    have hlt' : (m : ℝ) < n0 := by exact_mod_cast hlt
    have hab : |(m : ℝ) - n0| ≤ G := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact h
    have heq := cls_eq hDG hpack hm hn0P hab
    have h0 := hmin m hm hlt
    rw [hobs] at h0
    simp only at h0
    rw [heq] at h0
    exact hn0obs h0
  have hn0cls : n0 ∈ cls Pf G n0 := mem_cls.mpr ⟨hn0P, by simpa using hG⟩
  set kstar := (cls Pf G n0).max' ⟨n0, hn0cls⟩ with hk
  have hkcls : kstar ∈ cls Pf G n0 := max'_mem _ _
  have hkP : kstar ∈ Pf := (mem_cls.mp hkcls).1
  have hn0k : n0 ≤ kstar := le_max' _ _ hn0cls
  have hkD : (kstar : ℝ) - n0 < D := by
    have := cls_lt hpack hn0P hkcls
    rw [abs_lt] at this
    exact this.2
  have hkR : (kstar : ℝ) < R := by linarith
  -- the class of `n_0` is `𝒫 ∩ [n_0, k_*]`
  have hcls_in : ∀ n ∈ cls Pf G n0, n0 ≤ n ∧ n ≤ kstar := by
    intro n hn
    refine ⟨?_, le_max' _ _ hn⟩
    by_contra hlt
    have hlt := not_le.mp hlt
    obtain ⟨hnP, habs⟩ := mem_cls.mp hn
    have h1 := hA n hnP hlt
    have hlt' : (n : ℝ) < n0 := by exact_mod_cast hlt
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at habs
    linarith
  have hin_cls : ∀ n ∈ Pf, n0 ≤ n → n ≤ kstar → n ∈ cls Pf G n0 := by
    intro n hnP h1 h2
    refine mem_cls.mpr ⟨hnP, ?_⟩
    have h1' : (n0 : ℝ) ≤ n := by exact_mod_cast h1
    have h2' : (n : ℝ) ≤ kstar := by exact_mod_cast h2
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hzero : ∀ n : ℕ, (n : ℝ) < R → n ∉ Pf → coeff n U = 0 := by
    intro n hn hnP
    by_contra h
    exact hnP (hsupp n (by exact_mod_cast hn) h)
  refine ⟨n0, kstar, hn0k, hn0J, hkD, hkR, ?_, ?_, ?_⟩
  · -- the gap
    intro n hkn hnG
    by_contra h
    have hnR : (n : ℝ) < R := by linarith
    have hnP : n ∈ Pf := hsupp n (by exact_mod_cast hnR) h
    have hkn' : (kstar : ℝ) < n := by exact_mod_cast hkn
    have hab : |(kstar : ℝ) - n0| ≤ G := by
      have := cls_lt hpack hn0P hkcls
      linarith
    have heq := cls_eq hDG hpack hkP hn0P hab
    have hnk : n ∈ cls Pf G kstar := by
      refine mem_cls.mpr ⟨hnP, ?_⟩
      rw [abs_of_nonneg (by linarith)]
      linarith
    rw [heq] at hnk
    have := (hcls_in n hnk).2
    omega
  · -- `α^{n_0} β = Σ_{n ≤ k_*} u_n α^n`: the earlier packets contribute `0`
    have hearly : ∑ n ∈ range n0, coeff n U * α ^ n = 0 := by
      set Pl := Pf.filter fun n => n < n0 with hPl
      have h1 : ∑ n ∈ range n0, coeff n U * α ^ n = ∑ n ∈ Pl, coeff n U * α ^ n := by
        symm
        refine sum_subset (fun n hn => mem_range.mpr (mem_filter.mp hn).2) ?_
        intro n hn hnPl
        have hnlt := mem_range.mp hn
        have hnP : n ∉ Pf := fun hP => hnPl (mem_filter.mpr ⟨hP, hnlt⟩)
        have : (n : ℝ) < R := by
          have : (n : ℝ) < n0 := by exact_mod_cast hnlt
          linarith
        rw [hzero n this hnP, zero_mul]
      set Mins := Pl.filter fun c => ∀ b ∈ Pf, b < c → G < (c : ℝ) - b with hMins
      have hU : Pl = Mins.biUnion (cls Pf G) := by
        ext n
        constructor
        · intro hn
          obtain ⟨hnP, hnlt⟩ := mem_filter.mp hn
          have hncls : n ∈ cls Pf G n := mem_cls.mpr ⟨hnP, by simpa using hG⟩
          set c := (cls Pf G n).min' ⟨n, hncls⟩
          have hccls : c ∈ cls Pf G n := min'_mem _ _
          have hcP : c ∈ Pf := (mem_cls.mp hccls).1
          have hcn : c ≤ n := min'_le _ _ hncls
          have hceq : cls Pf G c = cls Pf G n := by
            refine cls_eq hDG hpack hcP hnP (mem_cls.mp hccls).2
          refine mem_biUnion.mpr ⟨c, ?_, ?_⟩
          · refine mem_filter.mpr ⟨mem_filter.mpr ⟨hcP, by omega⟩, fun b hb hbc => ?_⟩
            by_contra hbG
            have hbG := not_lt.mp hbG
            have hbc' : (b : ℝ) < c := by exact_mod_cast hbc
            have hbeq : cls Pf G b = cls Pf G c := by
              refine cls_eq hDG hpack hb hcP ?_
              rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              exact hbG
            have hbb : b ∈ cls Pf G b := mem_cls.mpr ⟨hb, by simpa using hG⟩
            rw [hbeq, hceq] at hbb
            have := min'_le _ _ hbb
            omega
          · rw [hceq]
            exact hncls
        · intro hn
          obtain ⟨c, hcM, hnc⟩ := mem_biUnion.mp hn
          obtain ⟨hcPl, hcmin⟩ := mem_filter.mp hcM
          obtain ⟨hcP, hclt⟩ := mem_filter.mp hcPl
          obtain ⟨hnP, _⟩ := mem_cls.mp hnc
          refine mem_filter.mpr ⟨hnP, ?_⟩
          by_contra hge
          have hge := not_lt.mp hge
          have h1 := hA c hcP hclt
          have h2 := cls_lt hpack hcP hnc
          have hge' : (n0 : ℝ) ≤ n := by exact_mod_cast hge
          rw [abs_lt] at h2
          linarith
      have hdisj : (Mins : Set ℕ).PairwiseDisjoint (cls Pf G) := by
        intro c hc c' hc' hcc'
        refine Finset.disjoint_left.mpr fun n hn hn' => hcc' ?_
        have hcP : c ∈ Pf := (mem_filter.mp (mem_filter.mp hc).1).1
        have hcP' : c' ∈ Pf := (mem_filter.mp (mem_filter.mp hc').1).1
        have h1 := cls_lt hpack hcP hn
        have h2 := cls_lt hpack hcP' hn'
        have h3 : |(c : ℝ) - c'| ≤ G := by
          have := abs_sub_le (c : ℝ) n c'
          rw [abs_sub_comm (c : ℝ) n] at this
          linarith
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have := (mem_filter.mp hc').2 c hcP hlt
          rw [abs_sub_comm, abs_of_nonneg (by
            have : (c : ℝ) < c' := by exact_mod_cast hlt
            linarith)] at h3
          linarith
        · have := (mem_filter.mp hc).2 c' hcP' hlt
          rw [abs_of_nonneg (by
            have : (c' : ℝ) < c := by exact_mod_cast hlt
            linarith)] at h3
          linarith
      rw [h1, hU, sum_biUnion hdisj]
      refine sum_eq_zero fun c hc => ?_
      obtain ⟨hcPl, _⟩ := mem_filter.mp hc
      obtain ⟨hcP, hclt⟩ := mem_filter.mp hcPl
      have := hmin c hcP hclt
      rw [hobs] at this
      simp only at this
      rw [← this]
      exact sum_congr rfl fun n _ => mul_comm _ _
    rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le n0) (by omega : n0 ≤ kstar + 1),
      ← range_eq_Ico, hearly, zero_add, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have := (mem_Ico.mp hn).1
    rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' this]
  · -- `β ≠ 0`
    intro hβ
    have h1 : α ^ n0 * (∑ n ∈ Ico n0 (kstar + 1), coeff n U * α ^ (n - n0)) = obs n0 := by
      rw [mul_sum, hobs]
      simp only
      symm
      have hsub : cls Pf G n0 ⊆ Ico n0 (kstar + 1) := fun n hn => by
        have := hcls_in n hn
        exact mem_Ico.mpr ⟨this.1, by omega⟩
      rw [sum_subset hsub ?_]
      · refine sum_congr rfl fun n hn => ?_
        have := (mem_Ico.mp hn).1
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' this, mul_comm]
      · intro n hn hncls
        obtain ⟨h1, h2⟩ := mem_Ico.mp hn
        have hnP : n ∉ Pf := fun hP => hncls (hin_cls n hP h1 (by omega))
        have hnR : (n : ℝ) < R := by
          have : (n : ℝ) ≤ kstar := by exact_mod_cast (show n ≤ kstar by omega)
          linarith
        rw [hzero n hnR hnP, mul_zero]
    rw [hβ, mul_zero] at h1
    exact hn0obs h1.symm

end Packets

section Gap

variable {F : Type*} [NormedField F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- `a^{n_0} (δ a^{k-n_0}) = Σ_{n ≤ k} z_n a^n` for `δ = gapDelta z a k`. -/
theorem gapDelta_mul (z : ℕ → F) {a : F} (ha : a ≠ 0) {n0 k : ℕ} (hk : n0 ≤ k) :
    a ^ n0 * (gapDelta z a k * a ^ (k - n0)) = ∑ n ∈ range (k + 1), z n * a ^ n := by
  unfold gapDelta
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hn)
  have e1 : a ^ k = a ^ n * a ^ (k - n) := by rw [← pow_add, Nat.add_sub_cancel' hn']
  have e2 : a ^ k = a ^ n0 * a ^ (k - n0) := by rw [← pow_add, Nat.add_sub_cancel' hk]
  have hp : a ^ (k - n) ≠ 0 := pow_ne_zero _ ha
  calc a ^ n0 * (z n * (a ^ (k - n))⁻¹ * a ^ (k - n0))
      = z n * (a ^ n0 * a ^ (k - n0)) * (a ^ (k - n))⁻¹ := by ring
    _ = z n * (a ^ n * a ^ (k - n)) * (a ^ (k - n))⁻¹ := by rw [← e2, e1]
    _ = z n * a ^ n := by field_simp

end Gap

section Integral

variable {E : Type*} [Field E] [NumberField E]

theorem exp_calpha {aα : ℕ} (α : E) (haα : 0 < aα) :
    exp (calpha aα α) = aα * max 1 (house α) := by
  rw [calpha, exp_add, exp_log (by exact_mod_cast haα), max_house_eq]

/-- **`β_*` is an algebraic integer**, with its house (printed "Lower bound for `β`"). -/
theorem beta_star (α : E) {aα : ℕ} (haα : 0 < aα) (hint : IsIntegral ℤ ((aα : E) * α))
    (u : ℕ → E) {QU n0 kstar g' : ℕ} {Bu : ℝ} (hB0 : 0 ≤ Bu)
    (hu : ∀ n ∈ Ico n0 (kstar + 1), IsIntegral ℤ ((QU : E) * u n))
    (hB : ∀ n ∈ Ico n0 (kstar + 1), house ((QU : E) * u n) ≤ Bu) (hg : kstar - n0 ≤ g') :
    IsIntegral ℤ (((QU * aα ^ g' : ℕ) : E) * ∑ n ∈ Ico n0 (kstar + 1), u n * α ^ (n - n0)) ∧
      house (((QU * aα ^ g' : ℕ) : E) * ∑ n ∈ Ico n0 (kstar + 1), u n * α ^ (n - n0)) ≤
        ((kstar + 1 - n0 : ℕ) : ℝ) * Bu * exp (g' * calpha aα α) := by
  have hterm : ∀ n ∈ Ico n0 (kstar + 1), ((QU * aα ^ g' : ℕ) : E) * (u n * α ^ (n - n0)) =
      ((QU : E) * u n) * (((aα : E) * α) ^ (n - n0) * (aα : E) ^ (g' - (n - n0))) := by
    intro n hn
    have h1 : n - n0 ≤ g' := by have := mem_Ico.mp hn; omega
    have e : (aα : E) ^ g' = (aα : E) ^ (n - n0) * (aα : E) ^ (g' - (n - n0)) := by
      rw [← pow_add, Nat.add_sub_cancel' h1]
    push_cast
    rw [e, mul_pow]
    ring
  rw [mul_sum, sum_congr rfl hterm]
  have hE : 1 ≤ max 1 (house α) := le_max_left _ _
  have haR : (1 : ℝ) ≤ aα := by exact_mod_cast haα
  have hexp : exp (g' * calpha aα α) = ((aα : ℝ) * max 1 (house α)) ^ g' := by
    rw [← exp_calpha α haα, ← Real.exp_nat_mul]
  refine ⟨IsIntegral.sum _ fun n hn => (hu n hn).mul ((hint.pow _).mul
    ((isIntegral_natCast _).pow _)), ?_⟩
  refine (house_sum_le_sum_house _ _).trans ?_
  have hbound : ∀ n ∈ Ico n0 (kstar + 1), house (((QU : E) * u n) *
      (((aα : E) * α) ^ (n - n0) * (aα : E) ^ (g' - (n - n0)))) ≤
        Bu * exp (g' * calpha aα α) := by
    intro n hn
    have h1 : n - n0 ≤ g' := by have := mem_Ico.mp hn; omega
    refine (house_mul_le _ _).trans ?_
    refine mul_le_mul (hB n hn) ?_ (house_nonneg _) hB0
    refine (house_mul_le _ _).trans ?_
    rw [house_pow, house_pow, house_nat_mul, house_natCast', hexp]
    have hb : (aα : ℝ) * house α ≤ aα * max 1 (house α) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
    have ha' : (aα : ℝ) ≤ aα * max 1 (house α) := by nlinarith
    calc ((aα : ℝ) * house α) ^ (n - n0) * (aα : ℝ) ^ (g' - (n - n0))
        ≤ ((aα : ℝ) * max 1 (house α)) ^ (n - n0) *
            ((aα : ℝ) * max 1 (house α)) ^ (g' - (n - n0)) :=
          mul_le_mul (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) hb _)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) ha' _) (pow_nonneg (Nat.cast_nonneg _) _)
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hE)) _)
      _ = ((aα : ℝ) * max 1 (house α)) ^ g' := by rw [← pow_add, Nat.add_sub_cancel' h1]
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc]

end Integral

end

end CandidateI.Thin.Arith
