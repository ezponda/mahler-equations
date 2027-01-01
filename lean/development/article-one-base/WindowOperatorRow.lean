import WindowOperatorChoices
import WindowActualIsolation
import WindowRegularSum
import WindowImpulseRow

/-! Read the local slot coefficient using the fixed operator row.
The displayed right hand sides are independent of the other slots'
multipliers and of the common Taylor cutoff. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L ρ δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ} {P : WindowBoxTag S G I → Polynomial ℤ}

private theorem slotIndexCut (u : I → ℕ) (j : I) (up : 0 < u j)
    (cut : (∑ j, u j * index S (a j)) ≤ N) : index S (a j) ≤ N :=
  ((Nat.le_mul_of_pos_left _ up).trans (single_le_sum (f := fun i => u i*index S (a i))
    (fun _ _ => Nat.zero_le _) (mem_univ j))).trans cut

theorem regularOperatorRow
    (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (regular : Finset I) (f F B k NP : ℕ)
    (grid : WindowSlotGrid S (fun j => index S (a j)) (windowBoxSize (J := G) S a L δ mesh)
      regular f F B k L ρ δ)
    (residue : I → WindowResidue f) (cell : I → Fin k) (v : Y → S →₀ ℕ) {A : ℕ}
    (j : I) (hj : j ∈ regular) (i : MixedCopy m) (l : IntegralSeedLabel) (notImpulse : l ≠ .impulse)
    (E : (e (.inl i.1)).Tag ≃ (S →₀ ℕ)) (R : RowRing S)
    (support : WindowTagSupports e N v F A)
    (shape : ∀ n t, t ∈ (e (.inl i.1)).terms n ↔ (e (.inl i.1)).smooth t ≤ n)
    (data : ∀ t, (e (.inl i.1)).initial t = 1 ∧ (e (.inl i.1)).smooth t = index S (E t) ∧
      (e (.inl i.1)).scalar t = MvPowerSeries.coeff (E t) R ∧ (e (.inl i.1)).seed t = l)
    (pbudget : ∀ p : S, l.conductor.factorization p.val+NP ≤ K₀)
    (boxCap : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).natDegree ≤ B)
    (nCap : (windowBoxPositions S G a δ mesh).card ≤ NP)
    (crt : ∀ (p : S) q, q ∈ windowBoxPositions S G a δ mesh →
      ∀ d ∈ (P q).support, d ≠ 0 →
      let H := windowBoxSize S a L δ mesh q
      d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(NP+1)])
    (constant : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).coeff 0 ≠ 0)
    (large : 1 < L) :
    let u j := grid.u j (residue j) (cell j)
    let s := taggedSlotSpec (G := G) a δ mesh u regular
    (∀ d : GoodNearChoices a j P l.conductor B, d.val.total (a j) L δ < u j*index S (a j)) →
    (∑ j, u j*index S (a j)) ≤ N → (N:ℝ) ≤ L^2 →
    rowEntry (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P) s j i =
      ∑ d : GoodNearChoices a j P l.conductor B,
        MvPowerSeries.coeff (a j-d.val.mask) R *
          PowerSeries.coeff (d.val.multiplier*u j-d.val.correction (a j) L δ) l.series *
          d.val.weights P j := by
  intro u s fits cut cut2
  have gp := grid.unit j hj (residue j) (cell j)
  have up : 0 < u j := Nat.cast_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans large) _).trans_le gp.1)
  have raw (d : GoodNearChoices a j P l.conductor B) := mixedOperatorTag (N := N) hs i (a j) d.val
    (fun p hp => (d.property p hp).1) E R shape
    (fun t => ⟨(data t).1,(data t).2.1,(data t).2.2.1⟩) (slotIndexCut u j up cut)
  choose tag dil coeff using raw
  have inj := mixedOperatorDilationInj (N := N) hs i E (fun t => ⟨(data t).1,(data t).2.1⟩)
  have seed (t : CopyTag (e := e) (N := N) (mixedLabel m i)) : copySeed (mixedLabel m i) t = l :=
    (data t.val).2.2.2
  obtain ⟨someTag⟩ : Nonempty (CopyTag (e := e) (N := N) (mixedLabel m i)) :=
    ⟨tag ⟨0,fun _ hp => ((mem_filter.mp hp).2 rfl).elim⟩⟩
  have cond : l.conductor.primeFactors ⊆ S ∧ l.conductor ≤ F := by
    simpa only [← seed someTag,copySeed] using support.conductor _ _ someTag.property
  have smooth (t : CopyTag (e := e) (N := N) (mixedLabel m i)) :
      (copyDilation (mixedLabel m i) t).primeFactors ⊆ S := support.smooth _ _ t.property
  have sieve (t : CopyTag (e := e) (N := N) (mixedLabel m i))
      (U : Finset (WindowBoxTag S G I)) (d : WindowBoxTag S G I → ℕ) (bound : ∀ q, d q ≤ B)
      (bad : ⌊L^δ⌋₊ < l.conductor*
        (copyDilation (mixedLabel m i) t/(copyDilation (mixedLabel m i) t).gcd (index S (a j)))) :
      ¬ u j*index S (a j) ≡
        (∑ q ∈ U, d q*windowBoxSize S a L δ mesh q) [MOD copyDilation (mixedLabel m i) t] := by
    have eq : copyDilation (mixedLabel m i) t = (e (.inl i.1)).smooth t.val :=
      congrArg (fun z => (e (.inl i.1)).smooth t.val*z) (data t.val).1 |>.trans (mul_one _)
    have cap : (copyDilation (mixedLabel m i) t:ℝ) ≤ L^2 := by
      rw [eq]
      exact (by exact_mod_cast (shape N t.val).mp t.property :
        ((e (.inl i.1)).smooth t.val:ℝ) ≤ N).trans cut2
    exact (grid.sieve j hj (residue j) (cell j) d bound U _ (copyDilation_pos _ _) (smooth t) cap).2
      l.conductor cond.2 bad
  exact (regularRowChoiceSum hs cover u regular j i NP B l notImpulse seed tag inj dil fits
    boxCap nCap hj up smooth cond.1 pbudget (fun p => gp.2.2.2 p.val p.property) crt sieve constant).trans
    (sum_congr rfl fun d _ => by rw [coeff])

theorem impulseOperatorRow
    (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (u : I → ℕ) (regular : Finset I) (j : I) (i : MixedCopy m) (hj : j ∉ regular)
    (one : u j = 1) (l : IntegralSeedLabel)
    (E : (e (.inl i.1)).Tag ≃ (S →₀ ℕ)) (R : RowRing S)
    (shape : ∀ n t, t ∈ (e (.inl i.1)).terms n ↔ (e (.inl i.1)).smooth t ≤ n)
    (data : ∀ t, (e (.inl i.1)).initial t = 1 ∧ (e (.inl i.1)).smooth t = index S (E t) ∧
      (e (.inl i.1)).scalar t = MvPowerSeries.coeff (E t) R ∧ (e (.inl i.1)).seed t = l)
    (cut : (∑ j, u j*index S (a j)) ≤ N)
    (constant : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).coeff 0 ≠ 0) :
    rowEntry (e := e) (N := N) (H := windowBoxSize S a L δ mesh) (P := P)
      (taggedSlotSpec (G := G) a δ mesh u regular) j i =
      if l = .impulse then MvPowerSeries.coeff (a j) R else 0 := by
  let t := E.symm (a j)
  have eq : (e (.inl i.1)).smooth t = index S (a j) := by
    rw [(data t).2.1,show E t = a j from E.apply_symm_apply _]
  have up : 0 < u j := one ▸ Nat.one_pos
  have mem := (shape N t).mpr (eq ▸ slotIndexCut u j up cut)
  let tag : CopyTag (e := e) (N := N) (mixedLabel m i) := ⟨t,mem⟩
  have inj := mixedOperatorDilationInj (N := N) hs i E (fun t => ⟨(data t).1,(data t).2.1⟩)
  have dil : copyDilation (mixedLabel m i) tag = index S (a j) := by
    change (e (.inl i.1)).smooth t*(e (.inl i.1)).initial t = _
    rw [(data t).1,mul_one,eq]
  have scalar : copyScalar (mixedLabel m i) tag = MvPowerSeries.coeff (a j) R := by
    change (e (.inl i.1)).scalar t = _
    rw [(data t).2.2.1,show E t = a j from E.apply_symm_apply _]
  rw [impulseRowRead cover u regular j i hj one l (fun t => (data t.val).2.2.2) tag dil inj constant,scalar]

end ArticleI.Manuscript.WindowRawArrays
