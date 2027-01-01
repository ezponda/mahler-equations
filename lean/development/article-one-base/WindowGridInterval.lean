import WindowTupleGrid

/-! The selected multiplier cells also satisfy the exact interval
needed by the coefficient projection. -/
namespace ArticleI.Manuscript
open Filter Finset
open scoped Classical

/-- At each scale in an unbounded subsequence, for every target and
catalogue and every unit residue modulo the full conductor, choose
one multiplier per separated relative cell. Both exclusions use
the actual smooth dilation, with the original conductor cost. -/
theorem windowMultiplierGridExactInterval (S : Alphabet) (hs : PrimeSet S) (ρ δ : ℝ)
    (ρp : 0 < ρ) (δp : 0 < δ) (f fstar d k : ℕ) (fp : 0 < f) (fsp : 0 < fstar)
    (A : Type) [Fintype A] :
    ∃ (L : ℕ → ℝ), Tendsto L atTop atTop ∧ ∀ᶠ h : ℕ in atTop,
      1 < L h ∧ ∀ (Q : ℕ), 0 < Q → ∀ H : A → ℕ,
      ∃ u : {a : Fin f // a.val.Coprime f} → Fin k → ℕ,
        (∀ a j, (2*(k:ℝ)+1)*(L h)^ρ ≤ (u a j : ℝ) ∧ (u a j : ℝ) ≤ 2*(2*(k:ℝ)+1)*(L h)^ρ ∧
          u a j ≡ a.val.val [MOD f] ∧ (∀ p ∈ S, ¬ p ∣ u a j)) ∧
        (∀ a i j, i < j → (1/(2*(k:ℝ)+1)) ≤
          (u a j : ℝ)/((2*(k:ℝ)+1)*(L h)^ρ)-(u a i : ℝ)/((2*(k:ℝ)+1)*(L h)^ρ)) ∧
        ∀ a j (e : A → ℕ), (∀ i, e i ≤ d) → ∀ s : ℕ,
          0 < s → s.primeFactors ⊆ S → (s:ℝ) ≤ (L h)^2 →
          (∀ t : ℕ, 0 < t → (t:ℝ) ≤ (L h)^(ρ/2) →
            u a j*Q ≠ (∑ i, e i*H i)+t*s) ∧
          (∀ F : ℕ, F ≤ fstar → ⌊(L h)^δ⌋₊ < F*(s/s.gcd Q) →
            ¬ u a j*Q ≡ (∑ i, e i*H i) [MOD s]) := by
  obtain ⟨r,K,L,hr,grow,scales⟩ := windowChooseSieveSubsequence ρ δ ρp δp fstar fsp
  refine ⟨L,grow,?_⟩
  filter_upwards [scales,geometricMultiplierGrid S f (Fintype.card A) d k K r 2 hs fp hr (by decide)]
    with h geom select
  obtain ⟨large,half,modulus,cut⟩ := geom
  let V := (r^h)^2
  have vPos : 0 < V := by dsimp [V]; positivity
  have lp : 0 < L h := zero_lt_one.trans large
  have vEq : (V:ℝ) = (L h)^ρ := by
    rw [show (V:ℝ) = (r^h:ℝ)^2 by simp [V],half,← Real.rpow_natCast,
      ← Real.rpow_mul lp.le]
    congr 1
    norm_num
  let T := (Icc 1 ⌊(L h)^2⌋₊).filter (fun s : ℕ => s.primeFactors ⊆ S)
  have readT (s : ℕ) : s ∈ T ↔ 0 < s ∧ (s:ℝ) ≤ (L h)^2 ∧ s.primeFactors ⊆ S := by
    simp [T,Nat.le_floor_iff (show 0 ≤ (L h)^2 by positivity),Nat.succ_le_iff,and_assoc]
  refine ⟨large,fun Q Qp H => ?_⟩
  let encode := Fintype.equivFin A
  obtain ⟨u,read⟩ := select Q Qp (H ∘ encode.symm) T (fun s hs => ((readT s).mp hs).2.2)
    (fun s hs => ⟨((readT s).mp hs).1,
      by exact_mod_cast (((readT s).mp hs).2.1.trans_lt cut)⟩)
  refine ⟨u,?_,?_,?_⟩
  · intro a j
    have hu := read a j
    obtain ⟨lower,upper⟩ := multiplierCellBounds j (u a j) hu.1
    refine ⟨?_,?_,hu.2.1,hu.2.2.1⟩
    · rw [← vEq]
      simpa only [multiplierUnit,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
        (show ((multiplierUnit k V : ℕ):ℝ) ≤ (u a j:ℝ) by exact_mod_cast lower)
    · rw [← vEq]
      have bu : (u a j:ℝ) ≤ (2:ℝ)*(2*(k:ℝ)+1)*(V:ℝ) := by
        simpa [multiplierUnit,mul_assoc] using (show (u a j:ℝ) ≤ ((2*multiplierUnit k V : ℕ):ℝ)
          by exact_mod_cast upper)
      exact bu
  · intro a i j ij
    have vb : (V:ℝ) ≤ (u a j:ℝ)-(u a i:ℝ) := by
      have m := multiplierCellSeparation i j ij _ _ (read a i).1 (read a j).1
      have r : (u a i:ℝ)+(V:ℝ) ≤ u a j := by exact_mod_cast m
      linarith
    have pos : 0 < 2*(k:ℝ)+1 := by positivity
    rw [← sub_div,← vEq]
    apply (div_le_div_iff₀ pos (mul_pos pos (by exact_mod_cast vPos))).mpr
    rw [one_mul,mul_comm (2*(k:ℝ)+1)]
    exact mul_le_mul_of_nonneg_right vb pos.le
  · intro a j e bounds s sp smooth cutS
    have applyS := (read a j).2.2.2 (e ∘ encode.symm) (fun i => bounds (encode.symm i)) s
      ((readT s).mpr ⟨sp,cutS,smooth⟩)
    have sum_eq : (∑ i, (e ∘ encode.symm) i * (H ∘ encode.symm) i) = ∑ i, e i*H i :=
      Equiv.sum_comp encode.symm (fun i => e i*H i)
    rw [sum_eq] at applyS
    refine ⟨?_,?_⟩
    · intro t tp small
      rw [← half] at small
      exact applyS.1 t (mem_Icc.mpr ⟨tp,by exact_mod_cast small⟩)
    · intro F Fcap bad
      have ht := conductorIntegerSieveThreshold lp.le fsp Fcap bad
      have low : (2^h : ℕ) ≤ ⌊(L h)^δ/fstar⌋₊ :=
        (Nat.le_floor_iff (by positivity)).mpr (by simpa using modulus)
      exact applyS.2 (low.trans ht.le)

/-- Every slot and every residue are populated over a fixed tuple of
actual box labels. The data are uniform in the target tuple and the
catalogue at the current radius. The boxes may have equal size. -/
theorem windowTupleGridExactInterval (S : Alphabet) (hs : PrimeSet S) (ρ δ : ℝ)
    (ρp : 0 < ρ) (δp : 0 < δ) (f fstar d k : ℕ) (fp : 0 < f) (fsp : 0 < fstar)
    (A : Type) [Fintype A] :
    ∃ L : ℕ → ℝ, Tendsto L atTop atTop ∧ ∀ᶠ h : ℕ in atTop, 1 < L h ∧
      ∀ {I : Type} (Q : I → ℕ), (∀ i, 0 < Q i) → ∀ (H : A → ℕ) (slots : Finset I),
      ∃ grid : WindowSlotGrid S Q H slots f fstar d k (L h) ρ δ,
        ∀ i ∈ slots, ∀ a j, (2*(k:ℝ)+1)*(L h)^ρ ≤ (grid.u i a j:ℝ) := by
  obtain ⟨L,inf,available⟩ := windowMultiplierGridExactInterval S hs ρ δ ρp δp f fstar d k fp fsp A
  refine ⟨L,inf,?_⟩
  filter_upwards [available] with h atRadius
  refine ⟨atRadius.1,?_⟩
  intro I Q positive H slots
  choose v cell sep sieve using fun i => atRadius.2 (Q i) (positive i) H
  let u (i : I) (a : WindowResidue f) (j : Fin k) := if i ∈ slots then v i a j else 1
  refine ⟨⟨u,?_,?_,?_,?_⟩,?_⟩
  · intro i hi a j
    have bounds := cell i a j
    have scale : 0 ≤ (L h)^ρ := Real.rpow_nonneg (zero_lt_one.trans atRadius.1).le _
    have c1 : (1:ℝ) ≤ 2*(k:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have low := (le_mul_of_one_le_left scale c1).trans bounds.1
    simpa [u,hi] using And.intro low bounds.2
  · intro i hi
    simp [u,hi]
  · intro i hi
    simpa [u,hi] using sep i
  · intro i hi a j e bound U s sp sm cut
    obtain ⟨c,cb,cs⟩ := windowSieveSubset H e d bound U
    simpa [u,hi,cs] using sieve i a j c cb s sp sm cut

  · intro i hi a j
    simpa [u,hi] using (cell i a j).1

end ArticleI.Manuscript
