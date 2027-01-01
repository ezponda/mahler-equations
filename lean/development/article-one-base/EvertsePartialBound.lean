import EvertseDescentPlaces
import WindowShortSums

/-! The terminal step of Evertse's argument, in its exact integer
normalization. The estimate for tuples with no zero subsum is the
rational instance of Evertse's Theorem 2. -/
namespace ArticleI.Manuscript
open Finset
open scoped BigOperators

/-- All nonempty subsums are nonzero. This is stronger than the
condition on proper subsums of a minimal zero-sum tuple. -/
def NonvanishingSubsums {I : Type} (A : Finset I) (x : I → ℤ) : Prop :=
  ∀ B ⊆ A, B.Nonempty → ∑ i ∈ B, x i ≠ 0

/-- A uniform lower estimate for sums at any selected set of places.
Both the place subset and tuple are chosen after the positive constant. -/
def RationalPartialSumBound : Prop :=
  ∀ (I : Type) (A : Finset I), A.Nonempty → ∀ (S : Alphabet), PrimeSet S →
    ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ (T : Finset (SelectedPlace S)) (x : I → ℤ),
        NonvanishingSubsums A x →
        C * maximaProduct A T x *
          (placeMaximum (none : SelectedPlace S) A x)^(-ε) ≤
          coordinateProduct S A x * totalProduct A T x

theorem NonvanishingSubsums.nonzero {I : Type} {A : Finset I} {x : I → ℤ}
    (h : NonvanishingSubsums A x) {i : I} (hi : i ∈ A) : x i ≠ 0 := by
  simpa only [sum_singleton] using h {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)

private theorem boundedTuplesFinite {I : Type} [Fintype I] (N : ℕ) :
    {z : I → ℤ | minimalTupleHeight z ≤ N}.Finite := by
  apply (Set.Finite.pi' (fun _ : I => Set.finite_Icc (-(N:ℤ)) (N:ℤ))).subset
  intro z hz i
  have le : (z i).natAbs ≤ N :=
    (le_sup (s := univ) (f := fun i => (z i).natAbs) (mem_univ i)).trans hz
  have absle : |z i| ≤ (N:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast le
  exact abs_le.mp absle

private theorem droppedSum {n : ℕ} (z : Fin (n+1) → ℤ)
    (zero : ∑ i, z i = 0) : (∑ i : Fin n, z i.castSucc) = -z (Fin.last n) := by
  rw [Fin.sum_univ_castSucc] at zero
  exact (neg_eq_of_add_eq_zero_right (by rw [add_comm]; exact zero)).symm

private theorem droppedMaximum {n : ℕ} (S : Alphabet) (hs : PrimeSet S)
    (z : Fin (n+1) → ℤ) (zero : ∑ i, z i = 0)
    (primitive : ∀ k : ℕ, (∀ i, k ∣ (z i).natAbs) → k = 1) (p : S) :
    placeMaximum (some p) univ (fun j : Fin n => z j.castSucc) = 1 := by
  have pp := hs _ p.property
  have : Fact p.val.Prime := ⟨pp⟩
  apply le_antisymm
  · apply placeMaximum_le _ _ (by norm_num)
    intro i _
    change (padicNorm p.val (z i.castSucc : ℚ) : ℝ) ≤ 1
    exact_mod_cast padicNorm.of_int (p := p.val) (z i.castSucc)
  · obtain ⟨i,hi⟩ : ∃ i : Fin n, padicNorm p.val (z i.castSucc : ℚ) = 1 := by
      by_contra! no
      have div (i : Fin n) : (p.val : ℤ) ∣ z i.castSucc :=
        not_not.mp (mt (padicNorm.int_eq_one_iff _).mpr (no i))
      have dlast : (p.val : ℤ) ∣ z (Fin.last n) := by
        have d : (p.val : ℤ) ∣ ∑ i : Fin n, z i.castSucc :=
          Finset.dvd_sum (fun i _ => div i)
        rwa [droppedSum z zero,dvd_neg] at d
      have all (i : Fin (n+1)) : (p.val : ℤ) ∣ z i := by
        refine Fin.lastCases dlast div i
      exact pp.ne_one (primitive _ (fun i =>
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (all i))))
    have one : placeValue (some p) (z i.castSucc : ℚ) = 1 := by
      change (padicNorm p.val (z i.castSucc : ℚ) : ℝ) = 1
      rw [hi,Rat.cast_one]
    rw [← one]
    exact placeMaximum_spec (some p) (fun j : Fin n => z j.castSucc) (mem_univ i)

/-- The nonzero-subsum estimate implies primitive finiteness at every
length. This recovers the last coordinate's local factors and retains
the strict exponent gap. -/
theorem primitiveBandFinitenessOfPartialBound (bound : RationalPartialSumBound)
    (S : Alphabet) (hs : PrimeSet S) (n : ℕ) :
    PrimitiveBandFiniteness S (Fin n) := by
  cases n with
  | zero => exact primitiveBandFiniteness_short S 0 (by decide)
  | succ n =>
    by_cases small : n = 0
    · subst n
      exact primitiveBandFiniteness_short S 1 (by decide)
    have np : 0 < n := Nat.pos_of_ne_zero small
    intro θ θp θlt
    let ε := (1-θ)/2
    have ep : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C,Cp,est⟩ := bound (Fin n) univ (by exact ⟨⟨0,np⟩,mem_univ _⟩) S hs ε ep
    let δ := 1-ε-θ
    have δp : 0 < δ := by dsimp [δ,ε]; linarith
    let R := ((n:ℝ)^θ / C) ^ δ⁻¹
    obtain ⟨N,hN⟩ := exists_nat_ge ((n:ℝ)*R)
    apply (boundedTuplesFinite (I := Fin (n+1)) N).subset
    intro z hz
    let x (i : Fin n) := z i.castSucc
    have zero := hz.2.1.2.1
    have nz := hz.1
    have pr := hz.2.2.1
    have subsums : NonvanishingSubsums univ x := by
      intro A _ hA
      let B := A.map (Fin.castSuccEmb : Fin n ↪ Fin (n+1))
      have inside : B ⊂ (univ : Finset (Fin (n+1))) := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨subset_univ _,fun eq => ?_⟩
        have last : Fin.last n ∈ B := eq ▸ mem_univ _
        obtain ⟨i,_,e⟩ := mem_map.mp last
        exact Fin.castSucc_ne_last i e
      have nonempty : B.Nonempty := hA.map
      exact fun he => hz.2.1.2.2 B inside nonempty (by simpa [B,x] using he)
    have lower := est univ x subsums
    have sumx : (∑ j, x j) = -z (Fin.last n) := droppedSum z zero
    have prodEq :
        coordinateProduct S univ x * totalProduct univ (univ : Finset (SelectedPlace S)) x =
          coordinateProduct S univ z := by
      unfold coordinateProduct totalProduct
      rw [sumx,Int.cast_neg,Fin.prod_univ_castSucc]
      simp only [placeValue_neg,x]
    have maxEq : maximaProduct univ (univ : Finset (SelectedPlace S)) x =
        (minimalTupleHeight x : ℝ) := by
      unfold maximaProduct
      rw [Fintype.prod_option,placeMaximum_infinite]
      have one (p : S) : placeMaximum (some p) univ x = 1 :=
        droppedMaximum S hs z zero pr p
      simp only [one,prod_const_one,mul_one,minimalTupleHeight]
    let H : ℝ := minimalTupleHeight x
    have Hp : 0 < H := by
      let i : Fin n := ⟨0,np⟩
      change 0 < ((univ.sup fun j => (x j).natAbs : ℕ) : ℝ)
      exact_mod_cast (Int.natAbs_pos.mpr (nz i.castSucc)).trans_le
        (le_sup (s := univ) (f := fun j => (x j).natAbs) (mem_univ i))
    have fullHeight : (minimalTupleHeight z : ℝ) ≤ (n:ℝ)*H := by
      change ((univ.sup fun i => (z i).natAbs : ℕ) : ℝ) ≤ (n:ℝ)*H
      have lastBound : ((z (Fin.last n)).natAbs : ℝ) ≤ (n:ℝ)*H := by
        have b := placeValue_sum_le hs (none : SelectedPlace S) (univ : Finset (Fin n))
          (fun i => (x i : ℚ))
        rw [← Int.cast_sum,sumx,Int.cast_neg,placeValue_neg,placeValue_infinite_int] at b
        apply b.trans
        simp_rw [placeValue_infinite_int]
        calc
          _ ≤ ∑ _i : Fin n, H := sum_le_sum (fun i _ => by
            change ((x i).natAbs : ℝ) ≤ ((univ.sup fun j => (x j).natAbs : ℕ) : ℝ)
            exact_mod_cast (le_sup (s := univ) (f := fun j => (x j).natAbs) (mem_univ i)))
          _ = _ := by simp
      obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => (z i).natAbs)
      rw [hi]
      refine Fin.lastCases lastBound ?_ i
      intro j
      have le : ((z j.castSucc).natAbs : ℝ) ≤ H := by
        change ((x j).natAbs : ℝ) ≤ ((univ.sup fun j => (x j).natAbs : ℕ) : ℝ)
        exact_mod_cast (le_sup (s := univ) (f := fun j => (x j).natAbs) (mem_univ j))
      exact le.trans (le_mul_of_one_le_left Hp.le (by exact_mod_cast np))
    rw [prodEq,coordinateProduct_eq S hs _ z (fun i _ => nz i),maxEq,placeMaximum_infinite] at lower
    have lo : C * H^(1-ε) ≤ ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) := by
      rw [sub_eq_add_neg,Real.rpow_add Hp,Real.rpow_one]
      push_cast
      simpa only [H,minimalTupleHeight,← mul_assoc] using lower
    have hi : ((∏ i, outsideBandMass S (z i).natAbs : ℕ) : ℝ) ≤ (n:ℝ)^θ * H^θ := by
      apply hz.2.2.2.trans
      rw [← Real.mul_rpow (by positivity) Hp.le]
      exact Real.rpow_le_rpow (by positivity) fullHeight θp.le
    have boundR : H ≤ R := by
      apply (Real.rpow_le_rpow_iff Hp.le (by dsimp [R]; positivity) δp).mp
      rw [show R^δ = (n:ℝ)^θ / C from Real.rpow_inv_rpow (by positivity) δp.ne']
      rw [le_div_iff₀ Cp]
      have b := lo.trans hi
      rw [show 1-ε = δ+θ by dsimp [δ]; ring,Real.rpow_add Hp] at b
      exact (le_of_mul_le_mul_right (by simpa only [mul_assoc,mul_comm (H^δ) C] using b)
        (Real.rpow_pos_of_pos Hp θ))
    exact_mod_cast fullHeight.trans ((mul_le_mul_of_nonneg_left boundR (by positivity)).trans hN)

end ArticleI.Manuscript
