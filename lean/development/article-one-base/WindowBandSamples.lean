import WindowCommonScales
import AtomBandSlots

/-! Synchronize the independent operator rows with the signed
sample catalogue. Every tuple of candidate rows uses the same
scale, and its own fixed filter serves every multiplier tuple. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset Filter ArticleI.LabelledCoefficients

private theorem scaleByWindow (C ω : ℝ) (_Cp : 0 < C) (ωp : 0 < ω) :
    ∃ stride : ℕ, ∀ N : ℕ, ∀ᶠ L : ℝ in atTop,
      N ≤ ⌊L^ω⌋₊ ∧ C*L ≤ (⌊L^ω⌋₊:ℝ)^stride := by
  obtain ⟨s,hs⟩ := exists_nat_gt (1/ω)
  have he : 1 < ω*(s:ℝ) := by
    exact (by simpa only [mul_comm] using (div_lt_iff₀ ωp).mp hs)
  refine ⟨s,fun N => ?_⟩
  have grow := (tendsto_rpow_atTop ωp).eventually_ge_atTop (max 2 (N:ℝ))
  filter_upwards [grow,windowPowerMargin ((2:ℝ)^s*C) 1 (ω*s) he] with L lg cut
  let w := ⌊L^ω⌋₊
  have Lp := zero_lt_one.trans cut.1
  have wN : N ≤ w := (Nat.le_floor_iff (by positivity)).mpr ((le_max_right _ _).trans lg)
  have twice : L^ω ≤ 2*(w:ℝ) := by
    have round := Nat.lt_floor_add_one (L^ω)
    have two := (le_max_left _ _).trans lg
    exact le_of_lt (by linarith)
  have pw : L^(ω*(s:ℝ)) ≤ (2:ℝ)^s*(w:ℝ)^s := by
    rw [Real.rpow_mul (zero_lt_one.trans cut.1).le,Real.rpow_natCast,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) twice _
  refine ⟨wN,?_⟩
  apply le_of_mul_le_mul_left _ (pow_pos (by norm_num : (0:ℝ) < 2) s)
  have b : (2:ℝ)^s*C*L ≤ L^(ω*(s:ℝ)) := by simpa only [Real.rpow_one] using cut.2.le
  rw [← mul_assoc]
  exact b.trans pw

variable {S : Alphabet} {X Y : Type} [Fintype X] [Fintype Y]
variable {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {P₀ : MvPolynomial (X ⊕ Y) ℚ}

theorem bandSignedSamples (hs : PrimeSet S) (many : 2 ≤ S.card)
    (finite : ∀ n : ℕ, PrimitiveBandFiniteness S (Fin n))
    (Q : MvPolynomial S ℚ) (qu : MvPolynomial.constantCoeff (rationalOp Q) = 1)
    (label : X → IntegralSeedLabel) (B : X → RowRing S) (b : X → S →₀ ℕ)
    (operator : ∀ i, (rationalOp Q : RowRing S)*B i = (Manuscript.rayMonomial S (b i) : MvPolynomial S K))
    (indep : ∀ l : IntegralSeedLabel,
      LinearIndependent K (fun i : {i // label i = l} => (rayOperators S).mkQ (B i.val)))
    (m₀ : P₀.support) (top : WindowTop label P₀ m₀)
    (v : Y → S →₀ ℕ) (F A k₀ D f k : ℕ) (fp : 0 < f) (Fp : 0 < F) (A1 : 1 ≤ A)
    (support : ∀ N, WindowTagSupports e N v F A)
    (nonzeroRay : ∀ j, v j ≠ 0)
    (shape : ∀ j n t, t ∈ (e j).terms n ↔ (e j).smooth t ≤ n)
    (mixedTag : ∀ i t, (e (.inl i)).seed t = label i ∧ (e (.inl i)).initial t = 1)
    (order : ∀ j t, ((e j).seed t).order ≤ k₀)
    (degree : ∀ m ∈ P₀.support, (copies m).card ≤ D) :
    let I := MixedCopy m₀.val
    let V (j : I) := Fin (Fintype.card {i // label i = label j.1})
    let col (j : I) : V j ≃ {i // label i = label j.1} := (Fintype.equivFin _).symm
    let regular := regularCopies label m₀.val
    ∃ (ρ δ mesh ω : ℝ) (G H stride bound mass : ℕ) (L : ℕ → ℝ),
      0 < ρ ∧ 0 < δ ∧ 0 < ω ∧ ω < mesh ∧ ω < 1-δ ∧ (((S.card-1:ℕ):ℝ)*δ < ρ) ∧ 1 ≤ mass ∧ Tendsto L atTop atTop ∧
      ∀ N : ℕ, ∀ᶠ h : ℕ in atTop,
        let w := ⌊(L h)^ω⌋₊
        2 ≤ w ∧ N ≤ w ∧ 1 < L h ∧
        ∃ (a : ∀ j : I, V j → S →₀ ℕ) (M : ∀ j : I, Matrix (V j) (V j) ℚ),
          (∀ j v t, algebraMap ℚ K (M j v t) = MvPowerSeries.coeff (a j v) (B (col j t).val)) ∧
          (∀ j, (M j).det ≠ 0) ∧ (∀ j i t, |((M j)⁻¹) i t| ≤ (w:ℚ)^bound) ∧
          ∀ t : ∀ j : I, V j,
            Nonempty (SignedSampleGrid (fun j => a j (t j)) (L h) ρ δ mesh G F H f k w stride mass regular e P₀) := by
  intro I V col regular
  let R (j : I) (i : {i // label i = label j.1}) := B i.val
  let centres := (univ : Finset Y).image fun y p =>
    (v y p:ℝ)/(∑ s : S, Real.log (s.val:ℝ)*(v y s:ℝ))
  have nc : centres.card ≤ Fintype.card Y := (card_image_le).trans_eq card_univ
  obtain ⟨C,η,L₀,hC,hη,L₀p,rows⟩ :=
    bandChooseAllSlotBases S hs (fun j : I => {i // label i = label j.1}) R
      (fun j i => ⟨Manuscript.rayMonomial S (b i.val),rationalOp Q,qu,operator i.val⟩)
      (fun j => indep (label j.1)) (Fintype.card Y)
  obtain ⟨ρ,δ,mesh,ω,G,H,stride,mass,L,ρp,δp,ωp,ωm,ωδ,slope,pmass,inf,samples⟩ :=
    signedSamplesOnBand hs many finite C η hC hη label m₀ top v F A k₀ D f k fp Fp A1
      support nonzeroRay shape mixedTag order degree
  obtain ⟨s,scales⟩ := scaleByWindow C ω (zero_lt_one.trans hC) ωp
  choose exponent invert using fun j : I =>
    @atomBandUniformInverses S hs Q qu s (V j) inferInstance (instDecidableEqFin _)
  let bound := ∑ j : I, exponent j
  refine ⟨ρ,δ,mesh,ω,G,H,stride,bound,mass,L,ρp,δp,ωp,ωm,ωδ,slope,pmass,inf,fun N => ?_⟩
  filter_upwards [samples,inf.eventually (scales (max 2 N)),inf.eventually_ge_atTop L₀] with h legal scale large
  let w := ⌊(L h)^ω⌋₊
  have w2 : 2 ≤ w := (le_max_left _ _).trans scale.1
  refine ⟨w2,(le_max_right _ _).trans scale.1,legal.1,?_⟩
  obtain ⟨a,pos,lin,_,distance⟩ := rows (L h) large centres nc
  have cap (j : I) (v : V j) : index S (a j v) ≤ w^s :=
    by exact_mod_cast (pos j v).2.1.trans scale.2
  have ind (j : I) : LinearIndependent K
      (fun v t => MvPowerSeries.coeff (a j v) (B (col j t).val)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w h
    apply Fintype.linearIndependent_iff.mp (lin j) w
    funext i
    have hi := congrFun h ((col j).symm i)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,Equiv.apply_symm_apply] at hi ⊢
    exact hi
  have row (j : I) := (invert j w w2).choose_spec.2.2
    (fun t => B (col j t).val) (a j) (fun t => b (col j t).val)
    (fun t => operator (col j t).val) (cap j) (ind j)
  choose M read unit hb using row
  refine ⟨a,M,read,unit,?_,?_⟩
  · intro j i t
    exact (hb j i t).trans (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ w by omega))
      (single_le_sum (fun j _ => Nat.zero_le (exponent j)) (mem_univ j)))
  · intro t
    exact legal.2 (fun j => a j (t j)) (fun j => ⟨(pos j (t j)).1,(pos j (t j)).2.1⟩)
      (fun i j ne => distance i j ne (t i) (t j)) (fun i y =>
        (pos i (t i)).2.2 _ (mem_image_of_mem _ (mem_univ y)))

end ArticleI.Manuscript.WindowRawArrays
