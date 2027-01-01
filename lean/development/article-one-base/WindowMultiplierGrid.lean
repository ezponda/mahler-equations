import WindowSampleScale
import WindowRegularIsolation

/-! Concrete multiplier cells on the same real radius as the cover.
The dilations in the sieve range over the entire smooth cutoff. -/
namespace ArticleI.Manuscript
open Filter Finset

/-- At each scale in an unbounded subsequence, for every target and
catalogue and every unit residue modulo the full conductor, choose
one multiplier per separated relative cell. Both exclusions use
the actual smooth dilation, with the original conductor cost. -/
theorem windowMultiplierGrid (S : Alphabet) (hs : PrimeSet S) (ρ δ : ℝ)
    (ρp : 0 < ρ) (δp : 0 < δ) (f fstar d k : ℕ) (fp : 0 < f) (fsp : 0 < fstar)
    (A : Type) [Fintype A] :
    ∃ (L : ℕ → ℝ), Tendsto L atTop atTop ∧ ∀ᶠ h : ℕ in atTop,
      1 < L h ∧ ∀ (Q : ℕ), 0 < Q → ∀ H : A → ℕ,
      ∃ u : {a : Fin f // a.val.Coprime f} → Fin k → ℕ,
        (∀ a j, (L h)^ρ ≤ (u a j : ℝ) ∧ (u a j : ℝ) ≤ 2*(2*(k:ℝ)+1)*(L h)^ρ ∧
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
    have vU : V ≤ multiplierUnit k V :=
      Nat.le_mul_of_pos_left V (by simp)
    refine ⟨?_,?_,hu.2.1,hu.2.2.1⟩
    · rw [← vEq]
      exact_mod_cast vU.trans lower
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

/-- A sum over the active part of the filter is a single vector in
the sieve, obtained by putting zero at all other positions. -/
theorem windowSieveSubset {A : Type} [Fintype A] (H e : A → ℕ)
    (d : ℕ) (bounds : ∀ i, e i ≤ d) (U : Finset A) :
    ∃ c : A → ℕ, (∀ i, c i ≤ d) ∧ (∑ i, c i*H i) = ∑ i ∈ U, e i*H i := by
  classical
  refine ⟨fun i => if i ∈ U then e i else 0,fun i => ?_,?_⟩
  · by_cases hi : i ∈ U <;> simp [hi,bounds]
  · simp only [ite_mul,zero_mul,← Finset.sum_filter]
    congr 1
    ext i
    simp

end ArticleI.Manuscript
