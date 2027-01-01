import BandNormRows
import BandTranscendental

/-! Uniform control of Laurent exponents by rational coordinate degree. -/
namespace ArticleI.Manuscript
open Finset MvPolynomial
open scoped Classical

/-- The order on a Laurent character is the dot product of its exponent
vector with the orders of the individual operator coordinates. -/
theorem bandOrderOnCharacter {F S : Type} [Field F] [Fintype S]
    (order : Additive Fˣ →+ ℤ) (x : S → Fˣ) (b : S → ℤ) :
    order (Additive.ofMul (∏ p, x p ^ b p)) = ∑ p, (order (Additive.ofMul (x p))) * b p := by
  simp [ofMul_prod,ofMul_zpow,map_sum,mul_comm]

private theorem clearBandLinearFunctional {S : Type} [Fintype S] (f : (S → ℚ) →ₗ[ℚ] ℚ)
    (nz : f ≠ 0) : ∃ (m : ℚ) (b : S → ℤ), m ≠ 0 ∧ b ≠ 0 ∧
      ∀ v, m * f v = ∑ p, v p * (b p : ℚ) := by
  classical
  let basis := Pi.basisFun ℚ S
  let c (p : S) := f (basis p)
  let d (p : S) := (c p).den
  let m : ℚ := ∏ p, (d p : ℚ)
  let b (p : S) : ℤ := (∏ q ∈ univ.erase p, d q : ℕ) * (c p).num
  have mn : m ≠ 0 := prod_ne_zero_iff.mpr (fun p _ => by exact_mod_cast (c p).den_nz)
  have factor (p : S) : m * c p = b p := by
    change (∏ p, (d p : ℚ)) * c p = _
    rw [← prod_erase_mul _ (fun p => (d p : ℚ)) (mem_univ p),mul_assoc]
    have e : (d p : ℚ) * c p = (c p).num := by
      change ((c p).den : ℚ) * c p = _
      have nz : ((c p).den : ℚ) ≠ 0 := by exact_mod_cast (c p).den_nz
      rw [mul_comm]
      exact (eq_div_iff nz).mp (Rat.num_div_den (c p)).symm
    rw [e]
    push_cast [b]
    rfl
  have expand (v : S → ℚ) : f v = ∑ p, v p * c p := by
    conv_lhs => rw [← basis.sum_repr v]
    simp [basis,c,Pi.basisFun_repr,smul_eq_mul]
  have scaled (v : S → ℚ) : m*f v = ∑ p, v p*(b p : ℚ) := by
    rw [expand,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [← factor]
    ring
  refine ⟨m,b,mn,?_ ,scaled⟩
  intro zero
  apply nz
  apply LinearMap.ext
  intro v
  have e := scaled v
  simp [zero,mn] at e
  simpa using e

/-- Every exponent coordinate is bounded by the same constant times the
rational degree of the character in the given generators. The constant
precedes both the exponent vector and the rational representation. -/
theorem bandUniformExponentBound {F S : Type} [Fintype S] [Field F] [Algebra K F]
    (x : S → Fˣ) (generate : IntermediateField.adjoin K (Set.range (fun p => (x p : F))) = ⊤)
    (nonconstant : ∀ b : S → ℤ, b ≠ 0 → Transcendental K ((∏ p, x p ^ b p : Fˣ) : F)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ) (b : S → ℤ),
      BandRationalDegree (fun p => (x p : F)) H ((∏ p, x p ^ b p : Fˣ) : F) →
        ∀ p : S, |(b p : ℝ)| ≤ C * H := by
  classical
  let χ (b : S → ℤ) : Fˣ := ∏ p, x p ^ b p
  let rows : Set (S → ℚ) := {w | ∃ (order : Additive Fˣ →+ ℤ) (C : ℕ),
    (∀ p, w p = (order (Additive.ofMul (x p)) : ℚ)) ∧
    ∀ H (y : Fˣ), BandRationalDegree (fun p => (x p : F)) H (y : F) →
      |order (Additive.ofMul y)| ≤ (C : ℤ)*H}
  have span : Submodule.span ℚ rows = ⊤ := by
    by_contra fail
    have nz : (Submodule.span ℚ rows).dualAnnihilator ≠ ⊥ := fun h =>
      fail (Submodule.dualAnnihilator_eq_bot_iff.mp h)
    obtain ⟨f,kill,fn⟩ := (Submodule.span ℚ rows).dualAnnihilator.ne_bot_iff.mp nz
    obtain ⟨m,b,_,bn,scaled⟩ := clearBandLinearFunctional f fn
    obtain ⟨order,C,hit,bound⟩ := bandNormDetectsTranscendental _ generate (χ b) (nonconstant b bn)
    let w (p : S) : ℚ := order (Additive.ofMul (x p))
    have belongs : w ∈ rows := ⟨order,C,fun _ => rfl,bound⟩
    have zero := (Submodule.mem_dualAnnihilator f).mp kill w (Submodule.subset_span belongs)
    have dot : ∑ p, w p * (b p : ℚ) = (order (Additive.ofMul (χ b)) : ℚ) := by
      rw [bandOrderOnCharacter order x b]
      push_cast
      rfl
    have eq := scaled w
    rw [zero,mul_zero,dot] at eq
    exact hit.ne' (by exact_mod_cast eq.symm)
  let Bound (w : S → ℚ) := ∃ C : ℝ, 0 ≤ C ∧ ∀ H b,
    BandRationalDegree (fun p => (x p : F)) H (χ b : F) →
      |∑ p, (w p : ℝ)*(b p : ℝ)| ≤ C*H
  have controlled (w : S → ℚ) (hw : w ∈ Submodule.span ℚ rows) : Bound w := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨order,C,values,bound⟩ := hw
      refine ⟨C,Nat.cast_nonneg _,fun H b small => ?_⟩
      have dot : (∑ p, (w p : ℝ)*(b p : ℝ)) = (order (Additive.ofMul (χ b)) : ℝ) := by
        rw [bandOrderOnCharacter order x b]
        push_cast
        exact sum_congr rfl (fun p _ => by rw [values]; norm_cast)
      rw [dot]
      exact_mod_cast bound H (χ b) small
    | zero => exact ⟨0,le_rfl,fun _ _ _ => by simp⟩
    | add f g hf hg bf bg =>
      obtain ⟨C,hC,eC⟩ := bf
      obtain ⟨D,hD,eD⟩ := bg
      refine ⟨C+D,add_nonneg hC hD,fun H b small => ?_⟩
      simp only [Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]
      exact (abs_add_le _ _).trans ((add_le_add (eC H b small) (eD H b small)).trans_eq (by ring))
    | smul a f hf bf =>
      obtain ⟨C,hC,eC⟩ := bf
      refine ⟨|(a:ℝ)| * C,mul_nonneg (abs_nonneg _) hC,fun H b small => ?_⟩
      simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,← mul_sum,abs_mul]
      exact (mul_le_mul_of_nonneg_left (eC H b small) (abs_nonneg _)).trans_eq (by ring)
  have each (p : S) := controlled (Pi.single p 1) (by rw [span]; exact Submodule.mem_top)
  choose C nn bound using each
  refine ⟨1+∑ p, C p,add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun p _ => nn p)),
    fun H b small p => ?_⟩
  have e := bound p H b small
  have dot : (∑ q : S, ((Pi.single p 1 : S → ℚ) q : ℝ) * (b q : ℝ)) = b p := by
    rw [sum_eq_single p]
    · simp
    · intro q _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  rw [dot] at e
  exact e.trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (fun q _ => nn q) (mem_univ p)).trans (le_add_of_nonneg_left zero_le_one))
    (Nat.cast_nonneg H))

/-- The factor reduction supplies the actual field, coordinates, and
uniform exponent bound needed by the nonbinomial argument. -/
theorem bandFactorExponentBound (S : Alphabet) (D : MvPolynomial S K)
    (irr : Irreducible D) (regular : constantCoeff D ≠ 0) (terms : 3 ≤ D.support.card) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (x : S → Fˣ),
      (RingHom.ker (aeval (fun p => (x p : F)) : MvPolynomial S K →ₐ[K] F).toRingHom =
        Ideal.span {D}) ∧
      (∀ y : F, ∃ H, BandRationalDegree (fun p => (x p : F)) H y) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (H : ℕ) (b : S → ℤ),
        BandRationalDegree (fun p => (x p : F)) H ((∏ p, x p ^ b p : Fˣ) : F) →
          ∀ p : S, |(b p : ℝ)| ≤ C * H := by
  obtain ⟨F,field,algebra,x,ker,rep⟩ := bandFactorField S D irr regular
  have actual (y : F) : ∃ H, BandRationalDegree (fun p => (x p : F)) H y := by
    obtain ⟨N,Q,qn,eq⟩ := rep y
    exact ⟨max N.totalDegree Q.totalDegree,N,Q,le_max_left _ _,le_max_right _ _,qn,eq⟩
  exact ⟨F,field,algebra,x,ker,actual,bandUniformExponentBound x (bandCoordinatesGenerate _ actual)
    (bandNonbinomialCharacterTranscendental S D irr regular terms x ker)⟩

/-- Multiplying a character by a bounded rational coefficient gives a
nonconstant if one exponent is larger than the uniform degree bound. -/
theorem bandLargeCharacterNonconstant {F S : Type} [Fintype S] [Field F] [Algebra K F]
    (x : S → Fˣ) (C : ℝ)
    (control : ∀ (H : ℕ) (b : S → ℤ),
      BandRationalDegree (fun p => (x p : F)) H ((∏ p, x p ^ b p : Fˣ) : F) →
        ∀ p : S, |(b p : ℝ)| ≤ C * H)
    (H : ℕ) (b : S → ℤ) (p : S) (large : C*H < |(b p : ℝ)|)
    {y : F} (nz : y ≠ 0) (small : BandRationalDegree (fun p => (x p : F)) H y) :
    ∀ k : K, y * ((∏ p, x p ^ b p : Fˣ) : F) ≠ algebraMap K F k := by
  obtain ⟨N,Q,hn,hq,qn,eq⟩ := small
  let f : MvPolynomial S K →ₐ[K] F := aeval (fun p => (x p : F))
  have nn : f N ≠ 0 := by
    intro zero
    change y = f N / f Q at eq
    exact nz (by rw [eq,zero,zero_div])
  intro k equal
  apply large.not_ge
  apply control H b _ p
  refine ⟨MvPolynomial.C k*Q,N,?_,hn,nn,?_⟩
  · exact (totalDegree_mul _ _).trans (by simpa using hq)
  change _ = f (MvPolynomial.C k*Q) / f N
  rw [map_mul,aeval_C]
  apply (eq_div_iff nn).mpr
  have e := (eq_div_iff qn).mp eq
  change y * f Q = f N at e
  rw [← e,← equal]
  ring

end ArticleI.Manuscript
