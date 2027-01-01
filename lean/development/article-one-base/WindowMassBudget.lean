import WindowLabelMatching
import WindowOutsideBudget

/-! The outside-prime mass of the actual four kinds of addends. -/
noncomputable section
namespace ArticleI.Manuscript.WindowDegrees
open scoped Classical
open Finset Filter
variable {J M H Y : Type} [Fintype J] [Fintype M] [Fintype H] [Fintype Y]

/-- At a suitable scale the full signed equality fits the prescribed
outside-prime budget. A zero offset or a zero shift does not cost
anything. The strict exponent margin is independent of the labels. -/
theorem signedOutsideBudget (S : Alphabet) (d D N : ℕ)
    (ρ σ ω γ Ct Cs Cb : ℝ) (ρp : 0 ≤ ρ) (σp : 0 ≤ σ) (ωp : 0 ≤ ω)
    (cT : 1 ≤ Ct) (cS : 1 ≤ Cs) (cB : 1 ≤ Cb)
    (margin : (d:ℝ)*ρ+(D:ℝ)*σ+ω < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ (w : WindowDegrees J M H Y),
      Fintype.card J ≤ d → Fintype.card M + Fintype.card Y ≤ D → Fintype.card H ≤ N →
      (∀ j, ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ v.primeFactors ⊆ S ∧ w.target j = u*v ∧
        (u:ℝ) ≤ Ct*L^ρ) →
      (∀ m, ∃ t s : ℕ, 0 < t ∧ 0 < s ∧ s.primeFactors ⊆ S ∧ w.mixed m = t*s ∧
        (t:ℝ) ≤ Cs*L^σ) →
      (∀ y, ∃ t s : ℕ, 0 < t ∧ 0 < s ∧ s.primeFactors ⊆ S ∧ w.ray y = t*s ∧
        (t:ℝ) ≤ Cs*L^σ) →
      (∀ h, w.shift h = 0 ∨ ∃ e H : ℕ, 0 < e ∧ 0 < H ∧ H.primeFactors ⊆ S ∧
        w.shift h = e*H ∧ (e:ℝ) ≤ Cb) →
      (w.offset.natAbs : ℝ) ≤ L^ω →
      ((∏ x ∈ w.active, outsideBandMass S (w.signed x).natAbs : ℕ) : ℝ) ≤ L^γ := by
  let c := Ct^d * Cs^D * Cb^N
  let E := (d:ℝ)*ρ+(D:ℝ)*σ+ω
  filter_upwards [windowPowerMargin c E γ margin] with L grow
  intro w jCap mCap hCap tData mData yData shifts hOff
  have large := grow.1
  have lp : 0 < L := zero_lt_one.trans large
  let F (i : WindowTermLabel J M H Y) : ℝ := outsideBandMass S (w.signed i).natAbs
  have nn (i) : 0 ≤ F i := Nat.cast_nonneg _
  have small {n u v : ℕ} (up : 0 < u) (vp : 0 < v) (sub : v.primeFactors ⊆ S) (eq : n = u*v) :
      outsideBandMass S n ≤ u := by
    rw [eq,windowOutsideMassMultiply S up vp sub]
    exact windowOutsideMassLe S up
  have tc (j : J) : F (.target j) ≤ Ct*L^ρ := by
    obtain ⟨u,v,up,vp,sub,eq,cap⟩ := tData j
    change (outsideBandMass S (w.target j : ℤ).natAbs : ℝ) ≤ _
    rw [Int.natAbs_natCast]
    exact (by exact_mod_cast small up vp sub eq : (outsideBandMass S (w.target j):ℝ) ≤ u).trans cap
  have mc (m : M) : F (.mixed m) ≤ Cs*L^σ := by
    obtain ⟨u,v,up,vp,sub,eq,cap⟩ := mData m
    have h := small up vp sub eq
    change (outsideBandMass S (-(w.mixed m:ℤ)).natAbs : ℝ) ≤ _
    rw [Int.natAbs_neg,Int.natAbs_natCast]
    exact (by exact_mod_cast h : (outsideBandMass S (w.mixed m):ℝ) ≤ u).trans cap
  have rc (y : Y) : F (.ray y) ≤ Cs*L^σ := by
    obtain ⟨u,v,up,vp,sub,eq,cap⟩ := yData y
    have h := small up vp sub eq
    change (outsideBandMass S (-(w.ray y:ℤ)).natAbs : ℝ) ≤ _
    rw [Int.natAbs_neg,Int.natAbs_natCast]
    exact (by exact_mod_cast h : (outsideBandMass S (w.ray y):ℝ) ≤ u).trans cap
  have hc (i : H) : F (.shift i) ≤ Cb := by
    change (outsideBandMass S (-(w.shift i:ℤ)).natAbs : ℝ) ≤ _
    rw [Int.natAbs_neg,Int.natAbs_natCast]
    rcases shifts i with eq|⟨u,v,up,vp,sub,eq,cap⟩
    · simpa [eq,outsideBandMass] using cB
    · exact (by exact_mod_cast small up vp sub eq : (outsideBandMass S (w.shift i):ℝ) ≤ u).trans cap
  have oc : F .offset ≤ L^ω := by
    change (outsideBandMass S w.offset.natAbs : ℝ) ≤ _
    by_cases zero : w.offset.natAbs = 0
    · simpa [zero,outsideBandMass] using Real.one_le_rpow large.le ωp
    · exact (by exact_mod_cast windowOutsideMassLe S (Nat.pos_of_ne_zero zero) :
        (outsideBandMass S w.offset.natAbs : ℝ) ≤ w.offset.natAbs).trans hOff
  have productBound {A : Type} [Fintype A] (f : A → ℝ) (C : ℝ)
      (nonneg : ∀ i, 0 ≤ f i) (bound : ∀ i, f i ≤ C) :
      ∏ i, f i ≤ C ^ Fintype.card A := by
    calc
      _ ≤ ∏ _i : A, C := prod_le_prod₀ (fun i _ => nonneg i) (fun i _ => bound i)
      _ = _ := by simp
  have targetProd : (∏ j, F (.target j)) ≤ (Ct*L^ρ)^d :=
    (productBound _ _ (fun j => nn (.target j)) tc).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le cT (Real.one_le_rpow large.le ρp)) jCap)
  have mixedProd : (∏ m, F (.mixed m)) ≤ (Cs*L^σ)^(Fintype.card M) :=
    productBound _ _ (fun m => nn (.mixed m)) mc
  have rayProd : (∏ y, F (.ray y)) ≤ (Cs*L^σ)^(Fintype.card Y) :=
    productBound _ _ (fun y => nn (.ray y)) rc
  have shiftProd : (∏ h, F (.shift h)) ≤ Cb^N :=
    (productBound _ _ (fun h => nn (.shift h)) hc).trans (pow_le_pow_right₀ cB hCap)
  have mry : (∏ m, F (.mixed m))*(∏ y, F (.ray y)) ≤ (Cs*L^σ)^D := by
    have h := mul_le_mul mixedProd rayProd (prod_nonneg fun y _ => nn (.ray y)) (by positivity)
    rw [← pow_add] at h
    exact h.trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le cS (Real.one_le_rpow large.le σp)) mCap)
  have weights : ∏ i, F i = (∏ j, F (.target j)) *
      ((∏ m, F (.mixed m))*(∏ y, F (.ray y))) * (∏ h, F (.shift h)) * F .offset := by
    rw [← Equiv.prod_comp WindowTermLabel.equivSum.symm F]
    simp only [WindowTermLabel.equivSum,Equiv.coe_fn_symm_mk,Fintype.prod_sum_type,Fintype.prod_unique]
    ac_rfl
  have sub : ∏ i ∈ w.active, F i ≤ ∏ i, F i := by
    apply prod_le_prod_of_subset_of_one_le₀ (subset_univ _) (fun i _ => nn i)
    intro i _ _
    change (1:ℝ) ≤ (outsideBandMass S (w.signed i).natAbs : ℝ)
    exact_mod_cast Nat.succ_le_of_lt (outsideBandMass_pos S (w.signed i).natAbs)
  have endBound : (Ct*L^ρ)^d*(Cs*L^σ)^D*Cb^N*L^ω = c*L^E := by
    dsimp only [c,E]
    rw [mul_pow,mul_pow,← Real.rpow_natCast (L^ρ),← Real.rpow_natCast (L^σ),
      ← Real.rpow_mul lp.le,← Real.rpow_mul lp.le,Real.rpow_add lp,Real.rpow_add lp]
    rw [mul_comm (d:ℝ) ρ,mul_comm (D:ℝ) σ]
    ring
  have combine : (∏ i, F i) ≤ (Ct*L^ρ)^d*(Cs*L^σ)^D*Cb^N*L^ω := by
    rw [weights]
    have mixedNonneg : 0 ≤ (∏ m : M, F (.mixed m)) * (∏ y : Y, F (.ray y)) :=
      mul_nonneg (prod_nonneg fun _ _ => nn _) (prod_nonneg fun _ _ => nn _)
    have h1 := mul_le_mul targetProd mry mixedNonneg (by positivity)
    have h2 := mul_le_mul h1 shiftProd (prod_nonneg fun _ _ => nn _) (by positivity)
    exact mul_le_mul h2 oc (nn _) (by positivity)
  have rhs : (∏ x ∈ w.active, F x) ≤ L^γ :=
    sub.trans (combine.trans (endBound.trans_le grow.2.le))
  simpa only [F, Nat.cast_prod] using rhs

end ArticleI.Manuscript.WindowDegrees
