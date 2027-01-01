import ArticleIFrozen
import ArticleOne.I4DescensoMinimal
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter

theorem arithmetic : RationalPadicSubspaceTheorem :=
  rationalPadicSubspaceOfBoundedPrimitiveNormals
    (boundedNormalsOfNormalizedRationalSubspace
      (normalizedOfEffectiveRationalPrimePlaces (overRationalsOfPublishedEffectiveSubspace
        (show PublishedEffectiveSubspaceTheorem from w546447.w765667))))

theorem withCenter {I : Type} [DecidableEq I] (y : I → ℤ) (b : Finset I)
    (d : I) (hd : d ∉ b) (x : ℕ) (yd : y d = -(x:ℤ))
    (eq : ∑ k ∈ b, y k = x) (hm : ∀ a ⊂ b, ∑ k ∈ a, y k ≠ x) :
    MinimalZeroBlock y (insert d b) := by
  refine ⟨insert_nonempty _ _,by rw [sum_insert hd,yd,eq,neg_add_cancel],?_⟩
  intro u hu ne zero
  by_cases h : d ∈ u
  · have sub : u.erase d ⊂ b := by
      refine ⟨fun i hi => (mem_insert.mp (hu.1 (mem_erase.mp hi).2)).resolve_left
        (mem_erase.mp hi).1,fun rev => hu.2 ?_⟩
      exact insert_subset h (rev.trans (erase_subset _ _))
    apply hm _ sub
    have e := add_sum_erase u y h
    rw [zero,yd] at e
    omega
  · exact noZeroSubsum b y x eq hm u (fun i hi =>
      (mem_insert.mp (hu.1 hi)).resolve_left (fun e => h (e ▸ hi))) ne zero

theorem ratioSize (a b : ℤ) (hb : b ≠ 0) :
    a.natAbs ≤ bandRatioHeight a b * b.natAbs := by
  have g := Nat.gcd_dvd_left a.natAbs b.natAbs
  calc
    _ = a.natAbs / a.natAbs.gcd b.natAbs * a.natAbs.gcd b.natAbs :=
      (Nat.div_mul_cancel g).symm
    _ ≤ _ := Nat.mul_le_mul (le_max_left _ _)
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Nat.gcd_dvd_right _ _))

theorem fromSubspace (S : Alphabet) (hs : PrimeSet S) (M : ℕ)
    (γ ε : ℝ) (hg : 0 < γ) (he : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ {N x w n i : ℕ} (s p : Finset (Fin N)) (y : Fin N → ℤ)
      (d : Fin N) (cut : ℤ), d ∉ s → y d = -(x:ℤ) →
      (insert d s).card ≤ M → (∀ k ∈ insert d s, y k ≠ 0) →
      ((∏ k ∈ insert d s, outsideBandMass S (y k).natAbs : ℕ) : ℝ) ≤ L^γ →
      L^(γ+ε)*(cut:ℝ) < x →
      ∑ k ∈ s, y k = x → ∑ k ∈ p, y k = i →
      (∀ k ∈ p, (w:ℤ) < y k) → (∀ k ∈ s, k ∉ p → |y k| ≤ cut) →
      Nonempty (Expansion x w n i) := by
  filter_upwards [windowUniformBlockRatios S M
    (fun m _ => primitiveBandFinitenessOfSubspace arithmetic S hs m) γ ε hg he,
    eventually_ge_atTop (0:ℝ)] with L ratios hl
  intro N x w n i s p y d cut hd yd card nz mass room eq plus big small
  refine ⟨⟨N,s,p,y,cut,eq,plus,big,small,?_⟩⟩
  intro b sub sum minimal _ k hk
  have incl := insert_subset_insert d sub
  have cost : (∏ j ∈ insert d b, outsideBandMass S (y j).natAbs) ≤
      ∏ j ∈ insert d s, outsideBandMass S (y j).natAbs :=
    prod_le_prod_of_subset_of_one_le incl (fun j _ _ => outsideBandMass_pos S _)
  have bound := ratios y (insert d b) ((card_le_card incl).trans card)
    (fun j hj => nz j (incl hj)) (withCenter y b d (fun h => hd (sub h)) x yd sum minimal)
    ((Nat.cast_le.mpr cost).trans mass) d (mem_insert_self _ _) k (mem_insert_of_mem hk)
  have size := ratioSize (y d) (y k) (nz k (incl (mem_insert_of_mem hk)))
  rw [show (y d).natAbs = x by simp [yd]] at size
  by_contra! h
  have le : ((y k).natAbs : ℝ) ≤ cut := by
    have hh := (Int.cast_le (R := ℝ)).mpr (show ((y k).natAbs : ℤ) ≤ cut by simpa using h)
    simpa only [Int.cast_natCast] using hh
  exact (not_le_of_gt room) ((show (x:ℝ) ≤ (bandRatioHeight (y d) (y k):ℝ)*(y k).natAbs by
    exact_mod_cast size).trans (mul_le_mul bound le (by positivity) (Real.rpow_nonneg hl _)))

end I4Descenso
