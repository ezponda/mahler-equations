import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4DescensoLambertEval

namespace I4Descenso.Lambert
open ArticleI NumberField IntermediateField Finset Mesh
open scoped Classical
noncomputable section

def alphabet (S : Finset ℕ) := insert 3 (insert 2 S)

theorem alphabetPrimes {S : Finset ℕ} (hs : PrimeSet S) :
    PrimeSet (alphabet S) ∧ 2 ≤ (alphabet S).card := by
  apply Fib.twoSeedAlphabet (insert 2 S) _ (mem_insert_self _ _)
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · exact Nat.prime_two
  · exact hs p hp

/-- A single Lambert column of conductor one and order zero, normalized
in the integral seed basis of the scalar descent. -/
theorem oneColumn {S : Finset ℕ} (hs : PrimeSet S) (ω : ℕ → ℤ)
    (support : ∀ n, ω n ≠ 0 → n ∈ Fib.mono S) (growth : PolynomialGrowth ω)
    (infinite : (Function.support ω).Infinite) :
    ∃ A : Data (alphabet S) Unit, (∃ p, A.WeightBound p) ∧
      (Scalar.supportedWeights A ()).Infinite ∧
      A.columns.f () = 1 ∧ A.columns.order () = 0 ∧
      ∀ s r, A.columns.psi () s r = (ω s:ℚ) := by
  obtain ⟨a,ag,ak,l,ln,lread⟩ := Fib.lambertKind
  let A : Data (alphabet S) Unit :=
    ⟨fun _ => some a,fun _ n => (ω n:ℚ)/l,fun _ => by simp [ag]⟩
  have smooth (s : ℕ) (nz : ω s ≠ 0) : 0 < s ∧ s.primeFactors ⊆ alphabet S := by
    obtain ⟨pos,hm⟩ := Fib.monoSmooth hs (support s nz)
    exact ⟨pos,fun z hz => mem_insert_of_mem (mem_insert_of_mem (hm hz))⟩
  have inf : (Scalar.supportedWeights A ()).Infinite := by
    apply infinite.mono
    intro n nz
    obtain ⟨pos,hm⟩ := smooth n nz
    exact ⟨pos,hm,div_ne_zero (Int.cast_ne_zero.mpr nz) ln⟩
  have grow : ∃ p, A.WeightBound p := by
    obtain ⟨C,p,cap⟩ := growth
    obtain ⟨d,B,dp,h⟩ := finiteCost ({l⁻¹} : Finset ℚ)
    have hB := h l⁻¹ (mem_singleton_self _)
    let e := max d (C*B)
    refine ⟨p+e,?_⟩
    intro X
    have dcap : d ≤ (X+2)^(p+e) :=
      ((le_max_left _ _).trans (absorbNat e X)).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    have capB : C*(X+2)^p*B ≤ (X+2)^(p+e) := by
      rw [pow_add]
      calc
        _ = (X+2)^p*(C*B) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ ((le_max_right _ _).trans (absorbNat e X))
    refine ⟨d,dp,dcap,?_⟩
    intro i n hn
    have le : n ≤ X := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hn).1)
    have un : (ω n).natAbs ≤ C*(X+2)^p :=
      (cap n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have c := (Cost.int (ω n) un).mul hB
    have cost : Cost d (C*(X+2)^p*B) (A.c i n) := by
      simpa only [A,div_eq_mul_inv,one_mul] using c
    exact ⟨(cost.abs_bound dp).trans (Nat.cast_le.mpr capB), by
      obtain ⟨z,hz,_⟩ := cost
      exact ⟨z,hz⟩⟩
  refine ⟨A,grow,inf,ag,ak,?_⟩
  intro s r
  change (ω s:ℚ)/l * a.entry (r : ZMod a.g) = (ω s:ℚ)
  rw [lread r,div_mul_cancel₀ _ ln]

theorem smoothOnAlphabet {S : Finset ℕ} (hs : PrimeSet S) {ω : ℕ → ℤ}
    (support : ∀ n, ω n ≠ 0 → n ∈ Fib.mono S) :
    ∀ n, ω n ≠ 0 → 0 < n ∧ n.primeFactors ⊆ alphabet S := by
  intro s nz
  obtain ⟨pos,hm⟩ := Fib.monoSmooth hs (support s nz)
  exact ⟨pos,fun z hz => mem_insert_of_mem (mem_insert_of_mem (hm hz))⟩

def point (b : ℤ) : ℚ := (b:ℚ)⁻¹

theorem pointRealNorm {b : ℤ} (hb : 2 ≤ |b|) : ‖(point b : ℝ)‖ < 1 := by
  rw [point,Rat.cast_inv,Rat.cast_intCast,norm_inv,Real.norm_eq_abs]
  have h : (2:ℝ) ≤ |(b:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast hb
  exact (inv_lt_one₀ (by linarith : 0 < |(b:ℝ)|)).mpr (by linarith)

theorem pointMark {b : ℤ} (hb : 2 ≤ |b|) :
    Mark.Condition (Rat.castHom ℂ) (point b) 1 := by
  have bnz : b ≠ 0 := by intro bz; simp [bz] at hb
  have nz : point b ≠ 0 := inv_ne_zero (Int.cast_ne_zero.mpr bnz)
  have hc : Rat.castHom ℂ (point b) = ((point b : ℝ):ℂ) := by simp
  refine ⟨⟨norm_pos_iff.mpr ((map_ne_zero (Rat.castHom ℂ)).mpr nz),?_⟩,by decide,?_ ,?_⟩
  · rw [hc,Complex.norm_real]
    exact pointRealNorm hb
  · rw [pow_one,point,inv_inv]
    exact isIntegral_intCast b
  · intro σ ne _
    have eq : Mark.reciprocal (point b) 1 =
        algebraMap ℚ ℚ⟮((point b)⁻¹)^1⟯ (((point b)⁻¹)^1) := by
      apply Subtype.ext
      rfl
    rw [eq,σ.commutes] at ne
    exact (ne rfl).elim

theorem pointGenerates (b : ℤ) : ℚ⟮point b⟯ = ⊤ := by
  apply top_unique
  intro q _
  exact (show algebraMap ℚ ℚ q ∈ ℚ⟮point b⟯ from IntermediateField.algebraMap_mem _ _)

/-- For either sign of the base the prescribed rational place is the
unique contracting place at the reciprocal. -/
theorem pointContractingPlace {b : ℤ} (hb : 2 ≤ |b|) (v : Place ℚ) :
    mag v (point b) < 1 ↔ v = .inl (InfinitePlace.mk (Rat.castHom ℂ)) := by
  have mark := pointMark hb
  constructor
  · intro lt
    cases v with
    | inl v => exact congrArg Sum.inl (mark.unique_infinite (pointGenerates b) v lt)
    | inr v => exact (not_lt_of_ge (mark.finite v) lt).elim
  · rintro rfl
    exact mark.inside.2

def denominatorTerm (b : ℤ) (ω : ℕ → ℤ) (n : ℕ) : ℝ :=
  (ω n : ℝ) / ((b : ℝ)^n - 1)

theorem term_eq_denominatorTerm {b : ℤ} (nz : b ≠ 0) (ω : ℕ → ℤ) (n : ℕ) :
    term (point b : ℝ) ω n = denominatorTerm b ω n := by
  unfold term denominatorTerm
  rw [point,Rat.cast_inv,Rat.cast_intCast,inv_pow]
  let z := (b:ℝ)^n
  change (ω n:ℝ)*(z⁻¹/(1-z⁻¹)) = (ω n:ℝ)/(z-1)
  have zne : z ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.mpr nz)
  by_cases h : z = 1
  · simp [h]
  · have one : 1 - z⁻¹ ≠ 0 := by
      intro q
      have m := congrArg (· * z) q
      rw [sub_mul,one_mul,inv_mul_cancel₀ zne,zero_mul,sub_eq_zero] at m
      exact h m
    field_simp [zne,h,one]

/-- The arithmetic Lambert example in scalarcells, stated for a weight
extended by zero outside the positive smooth monoid. -/
theorem intBaseZeroExtended [ExternalInput.Evertse] {S : Finset ℕ} (hs : PrimeSet S) (b : ℤ) (hb : 2 ≤ |b|)
    (ω : ℕ → ℤ) (support : ∀ n, ω n ≠ 0 → n ∈ Fib.mono S)
    (growth : PolynomialGrowth ω) (infinite : (Function.support ω).Infinite) :
    Summable (denominatorTerm b ω) ∧ Transcendental ℚ (∑' n, denominatorTerm b ω n) := by
  have bnz : b ≠ 0 := by intro z; simp [z] at hb
  have termEq := funext (term_eq_denominatorTerm bnz ω)
  refine ⟨termEq ▸ termSummable (pointRealNorm hb) growth,?_⟩
  obtain ⟨A,⟨p,grow⟩,inf,fg,k,psi⟩ := oneColumn hs ω support growth infinite
  obtain ⟨primes,many⟩ := alphabetPrimes hs
  have tr := Scalar.scalarcells_markOne primes many A grow (fun _ _ _ => Subsingleton.elim _ _)
    ⟨(),inf⟩ (Rat.castHom ℂ) (pointMark hb) (pointGenerates b)
  rw [Fintype.sum_unique] at tr
  change Transcendental ℚ (valueAt ((point b : ℝ):ℂ) (input A.columns ())) at tr
  rw [columnValue A.columns () (by rw [fg]; decide) k ω growth psi
    (smoothOnAlphabet hs support) (pointRealNorm hb),termEq] at tr
  intro h
  exact tr (h.algHom Complex.ofRealHom.toRatAlgHom)

def extendWeights {S : Finset ℕ} (ω : Fib.mono S → ℤ) (n : ℕ) : ℤ :=
  if h : n ∈ Fib.mono S then ω ⟨n,h⟩ else 0

/-- The arithmetic example of scalarcells with weights on M_S itself. -/
theorem intBase [ExternalInput.Evertse] {S : Finset ℕ} (hs : PrimeSet S) (b : ℤ) (hb : 2 ≤ |b|)
    (ω : Fib.mono S → ℤ) (growth : ∃ C p : ℕ, ∀ n : Fib.mono S,
      (ω n).natAbs ≤ C*(n.val+2)^p) (infinite : (Function.support ω).Infinite) :
    Summable (fun n : Fib.mono S => (ω n:ℝ) / ((b : ℝ)^n.val - 1)) ∧
      Transcendental ℚ (∑' n : Fib.mono S, (ω n:ℝ) / ((b : ℝ)^n.val - 1)) := by
  let u := extendWeights ω
  have read (n : Fib.mono S) : u n.val = ω n := by
    exact dite_eq_left n.property
  have support (n : ℕ) (nz : u n ≠ 0) : n ∈ Fib.mono S := by
    by_contra h
    exact nz (dite_eq_right h)
  have ugrow : PolynomialGrowth u := by
    obtain ⟨C,p,cap⟩ := growth
    refine ⟨C,p,fun n => ?_⟩
    by_cases h : n ∈ Fib.mono S
    · simpa only [u,extendWeights,dite_eq_left h] using cap ⟨n,h⟩
    · simp [u,extendWeights,h]
  have sub : (Subtype.val : Fib.mono S → ℕ) '' (Function.support ω) ⊆ Function.support u := by
    rintro n ⟨m,hm,rfl⟩
    simpa only [Function.mem_support,read] using hm
  have uinf := (infinite.image Subtype.val_injective.injOn).mono sub
  obtain ⟨summable,tr⟩ := intBaseZeroExtended hs b hb u support ugrow uinf
  have eval (n : Fib.mono S) :
      denominatorTerm b u n.val = (ω n:ℝ) / ((b : ℝ)^n.val - 1) := by
    simp only [denominatorTerm,read]
  have eq : (∑' n : Fib.mono S, (ω n:ℝ) / ((b : ℝ)^n.val - 1)) =
      ∑' n, denominatorTerm b u n := by
    simp only [← eval]
    apply tsum_subtype_eq_of_support_subset (s := (Fib.mono S : Set ℕ))
    intro n nz
    apply support n
    intro h
    apply nz
    simp [denominatorTerm,h]
  refine ⟨?_,eq ▸ tr⟩
  change Summable (fun n : ↥(Fib.mono S : Set ℕ) =>
    (ω n:ℝ) / ((b : ℝ)^n.val - 1))
  simp_rw [← eval]
  exact summable.subtype (Fib.mono S : Set ℕ)

end
end I4Descenso.Lambert
