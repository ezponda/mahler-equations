import WindowIsolation

/-! Common-scale arithmetic isolation, with the minimal-sum theorem
exposed as an explicit arithmetic premise. -/
noncomputable section
namespace ArticleI.Manuscript
open scoped Classical
open Finset Filter

variable {S : Alphabet} {I M Y : Type} [Fintype I] [Fintype M] [Fintype Y]

/-- At one common scale, the outside-prime product and the exclusion
of pure filter blocks follow from the labelled data. The two sieves
are used only after matching. No partition or matching is supplied
by the caller. The remaining analytic input is the uniform bound
on Taylor indices of the actual retained summands. -/
theorem isolateWindowAtScale (S : Alphabet) (hs : PrimeSet S) (C η : ℝ)
    (hC : 1 < C) (hη : 0 < η) :
    ∃ Δ > (0:ℝ), ∀ (I M Y : Type) [Fintype I] [Fintype M] [Fintype Y]
      (J d D N B : ℕ), 0 < B → Fintype.card I ≤ d → 0 < d →
      Fintype.card M+Fintype.card Y ≤ D →
      Fintype.card (WindowBoxTag S J I) ≤ N →
      (∀ n : ℕ, n ≤ d+D+N+1 → PrimitiveBandFiniteness S (Fin n)) →
      ∀ (ρ σ ω γ ε δ C₁ c : ℝ),
      0 ≤ ρ → ρ ≤ σ → 0 ≤ ω → 0 < γ → 0 < ε → 0 < δ → 1 ≤ c →
      σ+γ+ε < Δ → ω+γ+ε < 1 → (d:ℝ)*ρ+(D:ℝ)*σ+ω < γ →
      ∀ᶠ L : ℝ in atTop, ∀ {a : I → S →₀ ℕ} {m : ℝ} {K : ℕ}
        (_cover : TaggedCoverAt S J a L δ m C₁ K)
        (f : WindowShiftData a J L δ m N B) (u : I → ℕ) (regular : Finset I)
        (copies : M → WindowOccurrence S) (ray : Y → S →₀ ℕ) (p q : Y → ℕ)
        (h : ℤ) (width small : ℕ),
      let w : WindowDegrees I M (WindowBoxTag S J I) Y :=
        ⟨fun i => u i*index S (a i),fun j => (copies j).degree,f.shift,
          fun y => p y*index S (q y • ray y),h⟩
      (∀ i, 0 < u i ∧ (u i:ℝ) ≤ c*L^ρ) →
      (∀ i, L ≤ (index S (a i) : ℝ) ∧ (index S (a i) : ℝ) ≤ C*L) →
      (∀ i j, i ≠ j →
        η ≤ ‖(fun v : S => (a i v : ℝ)/Real.log L) - (fun v : S => (a j v : ℝ)/Real.log L)‖) →
      (∀ y, ray y ≠ 0 ∧ 0 < p y ∧ (p y : ℝ) ≤ c*L^σ) →
      (∀ i y, η ≤ ‖(fun v : S => (a i v : ℝ)/Real.log L) -
        (fun v : S => (ray y v : ℝ)/(∑ s : S, Real.log (s.val : ℝ)*(ray y s : ℝ)))‖) →
      (∀ j, ((copies j).t:ℝ) ≤ c*L^σ) →
      (h.natAbs : ℝ) ≤ L^ω → h ≤ (width : ℤ) →
      (∀ k ∈ windowBoxPositions S J a δ m, width < windowBoxSize S a L δ m k) →
      (∑ i ∈ w.active, w.signed i = 0) →
      Fintype.card M ≤ Fintype.card I → N ≤ K →
      (∀ (j : M) (p : S), (copies j).label.conductor.factorization p.val+N ≤ K) →
      (∀ i ∉ regular, u i = 1) → (∀ i ∈ regular, ∀ p : S, ¬ p.val ∣ u i) →
      (Fintype.card M = Fintype.card I →
        (univ.filter fun j => (copies j).label ≠ .impulse).card ≤ regular.card) →
      (∀ j, (copies j).label = .impulse ∨
        (∃ h ∈ windowBoxPositions S J a δ m,
         (copies j).label.conductor*(copies j).s ∣ windowBoxSize S a L δ m h) →
        (copies j).t ≤ small) →
      (∀ i ∈ regular, ∀ (j : M) (A : Finset (WindowBoxTag S J I)),
        (∀ k ∈ A, 0 < f.shift k) → (copies j).t ≤ small →
        u i*index S (a i) ≠ (∑ k ∈ A, f.shift k)+(copies j).degree) →
      (∀ i ∈ regular, ∀ (j : M) (A : Finset (WindowBoxTag S J I)),
        (∀ k ∈ A, 0 < f.shift k) →
        ⌊L^δ⌋₊ < (copies j).label.conductor*((copies j).s/(copies j).s.gcd (index S (a i))) →
        ¬ u i*index S (a i) ≡ (∑ k ∈ A, f.shift k) [MOD (copies j).s]) →
      w.Isolated (a := a) u copies regular := by
  obtain ⟨Δ,Δp,matchWindow⟩ := WindowDegrees.matchGeometricWindow S hs C η hC hη
  refine ⟨Δ,Δp,?_⟩
  intro I M Y _ _ _ J d D N B Bp targetBound dPos copyBound boxBound finiteness
    ρ σ ω γ ε δ C₁ c ρp ρσ ωp γp εp δp cp separation offsetMargin massMargin
  have B1 : (1:ℝ) ≤ B := by exact_mod_cast Nat.succ_le_of_lt Bp
  have impulseFin : ∀ n : ℕ, n ≤ N+2 → PrimitiveBandFiniteness S (Fin n) :=
    fun n cap => finiteness n (by omega)
  filter_upwards [matchWindow I M (WindowBoxTag S J I) Y (d+D+N+1) finiteness
      σ ω γ ε c γp εp cp separation offsetMargin,
    WindowDegrees.signedOutsideBudget (J := I) (M := M) (H := WindowBoxTag S J I) (Y := Y)
      S d D N ρ σ ω γ c c B ρp (ρp.trans ρσ) ωp cp cp B1 massMargin,
    impulseSlotUnshifted (I := I) (M := M) (Y := Y) S N B C₁ δ δp Bp impulseFin,
    eventually_gt_atTop (1:ℝ)] with L matchAt massAt impulseAt large
  intro a m K cover f u regular copies ray p q h width small w units annuli sep rayData away
    tCap offset cap widthBox zero mixedCount NK allowance unitsOne coprime R smallCopies sieveSmall sieveCong
  have activeCount : w.active.card ≤ d+D+N+1 := by
    apply (card_le_univ _).trans
    have card := Fintype.card_congr (WindowTermLabel.equivSum (J := I) (M := M)
      (H := WindowBoxTag S J I) (Y := Y))
    have bEq : Fintype.card (WindowBoxTag S J I) =
        Fintype.card (S → Fin J) + Fintype.card (I × S) := Fintype.card_sum
    simp only [Fintype.card_sum,Fintype.card_unit] at card
    omega
  have bandPos (i : I) := indexPos hs (a i)
  have shifts : ∀ k, w.shift k = 0 ∨ ∃ e H : ℕ, 0 < e ∧ 0 < H ∧ H.primeFactors ⊆ S ∧
      w.shift k = e*H ∧ (e:ℝ) ≤ B := by
    intro k
    by_cases e : f.degree k = 0
    · exact Or.inl (by simp [w,WindowShiftData.shift,e])
    · have ep := Nat.pos_of_ne_zero e
      have present := f.present k ep
      exact Or.inr ⟨_,_,ep,cover.positive k present,cover.smooth k present,rfl,
        by exact_mod_cast f.bounded k⟩
  have mass := massAt w targetBound copyBound boxBound
    (fun i => ⟨_,_,(units i).1,bandPos i,smoothIndexPrimeFactors S hs _,rfl,(units i).2⟩)
    (fun j => ⟨_,_,(copies j).positive,(copies j).dilationPositive,(copies j).smooth,rfl,tCap j⟩)
    (fun y => ⟨_,_,(rayData y).2.1,indexPos hs _,smoothIndexPrimeFactors S hs _,rfl,(rayData y).2.2⟩)
    shifts offset
  have degreePos (k : WindowBoxTag S J I) (pos : 0 < w.shift k) : 0 < f.degree k := by
    apply Nat.pos_of_ne_zero
    intro eq
    exact pos.ne' (by simp [w,WindowShiftData.shift,eq])
  have noPure (i : I) (A : Finset (WindowBoxTag S J I)) (act : ∀ k ∈ A, 0 < w.shift k) :
      w.target i ≠ ∑ k ∈ A, w.shift k := by
    have on (k) (hk : k ∈ A) := degreePos k (act k hk)
    exact cover.noPureShifts hs i N (u i) (units i).1 NK A ((card_le_univ _).trans boxBound)
      (fun k hk => f.present k (on k hk)) f.degree f.filter
      (fun k hk => ⟨f.support k (on k hk),(on k hk).ne'⟩)
      (fun p k hk => f.residues p k (f.present k (on k hk)))
  obtain ⟨pair⟩ := matchAt w a u ray p q
    (fun i => ⟨(units i).1,(units i).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le large.le ρσ) (zero_le_one.trans cp)),rfl⟩)
    annuli sep (fun y => ⟨(rayData y).1,(rayData y).2.1,(rayData y).2.2,rfl⟩) away
    offset mixedCount zero activeCount mass noPure
  exact finishWindowIsolation hs cover f u regular copies (fun y => p y*index S (q y • ray y)) h
    w rfl pair cap widthBox boxBound allowance (fun i => (annuli i).1) (fun i => (units i).1)
    unitsOne coprime (R (Fintype.card_congr pair.copy.symm)) smallCopies sieveSmall sieveCong (impulseAt cover w pair f.degree)

end ArticleI.Manuscript
