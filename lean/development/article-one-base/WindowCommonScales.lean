import WindowSignedGrid
import WindowGridInterval
import WindowUniformFilters
import WindowRawTop
import WindowCutoffRadius
import WindowInverseCap

/-! Simultaneous construction of the filters, multiplier cells and
signed coefficient windows for every admissible row tuple at a
common unbounded sequence of radii. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset Filter ArticleI.LabelledCoefficients

private theorem targetBudget {S : Alphabet} {I : Type} [Fintype I] (a : I → S →₀ ℕ)
    (u : I → ℕ) {L ρ ω C c : ℝ} (large : 1 < L) (cp : 0 ≤ c)
    (ωcap : ω ≤ 1+ρ) (units : ∀ i, (u i:ℝ) ≤ c*L^ρ)
    (annuli : ∀ i, (index S (a i):ℝ) ≤ C*L) :
    (((∑ i, u i*index S (a i))+⌊L^ω⌋₊:ℕ):ℝ) ≤
      ((Fintype.card I:ℝ)*c*C+1)*L^(1+ρ) := by
  have lp := zero_lt_one.trans large
  have main : (∑ i, (u i:ℝ)*(index S (a i):ℝ)) ≤
      (Fintype.card I:ℝ)*c*C*L^(1+ρ) := calc
    _ ≤ ∑ _i : I, c*L^ρ*(C*L) := sum_le_sum fun i _ =>
      mul_le_mul (units i) (annuli i) (Nat.cast_nonneg _) (mul_nonneg cp (by positivity))
    _ = _ := by
      simp only [sum_const,card_univ,nsmul_eq_mul,Real.rpow_add lp,Real.rpow_one]
      ring
  have floor : (⌊L^ω⌋₊:ℝ) ≤ L^(1+ρ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le large.le ωcap)
  push_cast
  rw [add_mul,one_mul]
  exact add_le_add main floor

variable {S : Alphabet} {X Y : Type}
variable {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {P₀ : MvPolynomial (X ⊕ Y) ℚ}

/-- One filter serves every multiplier choice at the given tuple of
smooth targets. Its integer coefficients and degree bounds are
recorded before the normalized polar polynomial is read. -/
structure SignedSampleGrid {I : Type} [Fintype I] (a : I → S →₀ ℕ)
    (L ρ δ mesh : ℝ) (G F B f k w stride M : ℕ) (regular : Finset I)
    (e : ∀ j, WindowFactorExpansion (g j)) (P₀ : MvPolynomial (X ⊕ Y) ℚ) where
  grid : WindowSlotGrid S (fun j => index S (a j)) (windowBoxSize (J := G) S a L δ mesh)
    regular f F B k L ρ δ
  nodeLower : ∀ i ∈ regular, ∀ a' j, (2*(k:ℝ)+1)*L^ρ ≤ (grid.u i a' j:ℝ)
  coverConstant : ℝ
  cover : TaggedCoverAt S G a L δ mesh coverConstant (F+Fintype.card (WindowBoxTag S G I))
  filters : WindowBoxTag S G I → Polynomial ℤ
  boxCap : ∀ q ∈ windowBoxPositions S G a δ mesh, (filters q).natDegree ≤ B
  mass : ∀ q ∈ windowBoxPositions S G a δ mesh, filterMass (filters q) ≤ M
  constant : ∀ q ∈ windowBoxPositions S G a δ mesh, 0 < (filters q).coeff 0
  crt : ∀ (p : S) q, q ∈ windowBoxPositions S G a δ mesh →
    ∀ d ∈ (filters q).support, d ≠ 0 →
    let H := windowBoxSize S a L δ mesh q
    d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(Fintype.card (WindowBoxTag S G I)+1)]
  W : Polynomial K
  W_eq : W = combinedWindowFilter (windowBoxPositions S G a δ mesh) (windowBoxSize S a L δ mesh) filters
  W_integral : integerFilter W
  W_nonzero : W.coeff 0 ≠ 0
  coefficients : ∀ (residue : I → WindowResidue f) (cell : I → Fin k),
    let u j := grid.u j (residue j) (cell j)
    let s := taggedSlotSpec (G := G) a δ mesh u regular
    let x := ∑ j, s.target j
    let A := windowPolarPolynomial (H := windowBoxSize S a L δ mesh) (P := filters) e s P₀ (x+w)
    w ≤ x ∧ x ≤ w^stride ∧ ((x+w:ℕ):ℝ) ≤ L^2 ∧
    (∀ n < x, x-w ≤ n → PowerSeries.coeff n (filtered g P₀ W) = 0) ∧
    (∀ h ≤ w, PowerSeries.coeff (x+h) (filtered g P₀ W) =
        W.coeff 0*PowerSeries.coeff h (MvPolynomial.aeval g A))

/-- A top monomial fixes the slots before choosing any radius. The
window uses the same labelled cover and filter for every unit class
and cell tuple that belongs to a fixed target tuple. -/
theorem signedSamplesOnBand (hs : PrimeSet S) (many : 2 ≤ S.card)
    (finite : ∀ n : ℕ, PrimitiveBandFiniteness S (Fin n))
    (C η : ℝ) (hC : 1 < C) (hη : 0 < η)
    (label : X → IntegralSeedLabel) (m₀ : P₀.support) (top : WindowTop label P₀ m₀)
    (v : Y → S →₀ ℕ) (F A k₀ D f k : ℕ) (fp : 0 < f) (Fp : 0 < F) (A1 : 1 ≤ A)
    (support : ∀ N, WindowTagSupports e N v F A)
    (nonzeroRay : ∀ j, v j ≠ 0)
    (shape : ∀ j n t, t ∈ (e j).terms n ↔ (e j).smooth t ≤ n)
    (mixedTag : ∀ i t, (e (.inl i)).seed t = label i ∧ (e (.inl i)).initial t = 1)
    (order : ∀ j t, ((e j).seed t).order ≤ k₀)
    (degree : ∀ m ∈ P₀.support, (copies m).card ≤ D) :
    let I := MixedCopy m₀.val
    let regular := regularCopies label m₀.val
    ∃ (ρ δ mesh ω : ℝ) (G B stride M : ℕ) (L : ℕ → ℝ),
      0 < ρ ∧ 0 < δ ∧ 0 < ω ∧ ω < mesh ∧ ω < 1-δ ∧ (((S.card-1:ℕ):ℝ)*δ < ρ) ∧ 1 ≤ M ∧ Tendsto L atTop atTop ∧
      ∀ᶠ h : ℕ in atTop, 1 < L h ∧
        ∀ a : I → S →₀ ℕ,
          (∀ i, L h ≤ (index S (a i):ℝ) ∧ (index S (a i):ℝ) ≤ C*L h) →
          (∀ i j, i ≠ j →
            η ≤ ‖(fun p : S => (a i p:ℝ)/Real.log (L h)) - (fun p : S => (a j p:ℝ)/Real.log (L h))‖) →
          (∀ i y, η ≤ ‖(fun p : S => (a i p:ℝ)/Real.log (L h)) -
            (fun p : S => (v y p:ℝ)/(∑ s : S, Real.log (s.val:ℝ)*(v y s:ℝ)))‖) →
          Nonempty (SignedSampleGrid a (L h) ρ δ mesh G F B f k ⌊(L h)^ω⌋₊ stride M regular e P₀) := by
  intro I regular
  let d := Fintype.card I
  have count (m : P₀.support) : Fintype.card (MixedCopy m.val)+Fintype.card (RayCopy m.val) ≤ D := by
    have card := Fintype.card_congr (splitCopies m.val)
    rw [Fintype.card_sum] at card
    have original : Fintype.card (copies m.val) = (copies m.val).card := Fintype.card_coe _
    rw [card,original]
    exact degree _ m.property
  have dd : d ≤ D := (Nat.le_add_right _ _).trans (count m₀)
  obtain ⟨Δ,Δp,isolate⟩ := actualIsolationAtScale S hs C η hC hη many
  obtain ⟨ρ,δmax,ρp,δmaxp,parameters⟩ := windowChooseParameters d D S.card dd many Δ Δp
  obtain ⟨δ,mesh,C₁,G,δp,δcap,_,meshEq,C₁p,covers⟩ := windowTaggedCover S hs many C η δmax hC hη δmaxp
  let ω := δ/(8*(S.card:ℝ))
  have margins := parameters δ δp δcap
  have ωp : 0 < ω := margins.2.2.2.1
  have ωm : ω < mesh := by rw [meshEq]; exact margins.2.2.2.2.1
  have ωδ : ω < 1-δ := by
    apply ωm.trans
    rw [meshEq]
    exact margins.2.2.2.2.2.2.1
  have ω1 : ω < 1 := by linarith
  have meshMargin : (S.card:ℝ)*δ < ρ/2 := margins.2.2.2.2.2.2.2.1
  have ρone : 1+ρ < 2 := margins.2.2.2.2.2.2.2.2.2.2
  let NP := Fintype.card (WindowBoxTag S G I)
  let K₀ := F+NP
  let W₀ := D*(k₀+1)
  let B := (∏ p ∈ S, p^(NP+1))*(W₀+1)
  have Bp : 0 < B := Nat.mul_pos (prod_pos (fun p hp => pow_pos (hs p hp).pos _)) (Nat.succ_pos _)
  let cU : ℝ := 2*(2*(k:ℝ)+1)
  have cU1 : 1 ≤ cU := by dsimp [cU]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  let COut := (d:ℝ)*cU*C+1
  have COutp : 0 < COut := by dsimp [COut]; positivity
  let c := max cU ((F:ℝ)*COut)
  have c1 : 1 ≤ c := cU1.trans (le_max_left _ _)
  obtain ⟨stride,cutoffs⟩ := windowPrefixAtRadius ρ ω C cU ρp.le ωp ω1 ρone
    (zero_lt_one.trans hC) (zero_lt_one.trans_le cU1) d
  let : Nonempty I := Fintype.card_pos_iff.mp top.positive
  obtain ⟨filterMassBound,filtersExist⟩ := windowChooseUniformFilters S hs W₀ NP
  let M := max 1 filterMassBound
  obtain ⟨L,inf,grids⟩ := windowTupleGridExactInterval S hs ρ δ ρp δp f F B k fp Fp (WindowBoxTag S G I)
  refine ⟨ρ,δ,mesh,ω,G,B,stride,M,L,ρp,δp,ωp,ωm,ωδ,margins.2.2.2.2.2.2.2.2.1,le_max_left _ _,inf,?_⟩
  have cBudget (l : IntegralSeedLabel) (le : l.conductor ≤ F) (p : S) :
      l.conductor.factorization p.val+NP ≤ K₀ := by
    have powDiv := ((hs p p.property).pow_dvd_iff_le_factorization l.conductor_pos.ne').mpr
      (le_refl (l.conductor.factorization p.val))
    have cap := (Nat.lt_pow_self (n := l.conductor.factorization p.val) (hs p p.property).one_lt).le.trans
      (Nat.le_of_dvd l.conductor_pos powDiv)
    exact Nat.add_le_add_right (cap.trans le) _
  have isolates (m : P₀.support) := isolate I G d D NP B F A Bp A1 le_rfl top.positive le_rfl
    (fun n _ => finite n) ρ ω ((2*(D:ℝ)+2)*ρ) ρ δ C₁ c COut ρp.le ωp.le
    (by positivity) ρp δp C₁p c1 COutp (le_max_right _ _) meshMargin
    margins.1 margins.2.1 margins.2.2.1 (e := e) (m := m.val) (count m)
  have all := eventually_all.mpr isolates
  filter_upwards [grids,inf.eventually (covers K₀),inf.eventually all,inf.eventually (cutoffs 0),
    inf.eventually (windowSlotUnique S hs η hη (∏ p : S, p.val)),
    inf.eventually (windowPowerMargin F ω (1-δ) ωδ)] with h gridAt coverAt isoAt cutoffAt uniqueAt rayAt
  refine ⟨gridAt.1,?_⟩
  intro a band separated far
  let t := L h
  have tpos : 0 < t := zero_lt_one.trans gridAt.1
  let positions := windowBoxPositions S G a δ mesh
  let H := windowBoxSize (J := G) S a t δ mesh
  let w := ⌊t^ω⌋₊
  obtain ⟨cover⟩ := coverAt I a band separated
  obtain ⟨grid,nodeLower⟩ := gridAt.2 (fun j => index S (a j)) (fun j => indexPos hs (a j)) H regular
  obtain ⟨P,W,filters,fact,_⟩ := filtersExist positions H cover.positive
  have filterCap (q) (hq : q ∈ positions) : (P q).natDegree ≤ B := (filters q hq).2.1
  have constant (q) (hq : q ∈ positions) : 0 < (P q).coeff 0 := (filters q hq).1
  have crt (p : S) q (hq : q ∈ positions) j (hj : j ∈ (P q).support) (jn : j ≠ 0) :
      j*(H q/p.val^(H q).factorization p.val) ≡ 1 [MOD p.val^(NP+1)] :=
    (filters q hq).2.2.2 j hj jn p.val p.property
  have width := cover.windowRadiusBelowBoxes gridAt.1 ωm ω1 (fun i => (band i).1)
  have largeDegree (q) (hq : q ∈ positions) : w ≤ H q*(P q).natDegree := by
    have one : 1 ≤ W₀ := Nat.mul_pos (top.positive.trans_le dd) (Nat.succ_pos _)
    have hH : H q ≤ W₀*H q := Nat.le_mul_of_pos_left _ one
    exact (width q hq).le.trans (hH.trans ((Nat.le_add_right _ _).trans_eq (fact q hq).2))
  have rayRoom : (F:ℝ)*w ≤ t^(1-δ) :=
    (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg F)).trans rayAt.2.le
  let W' := combinedWindowFilter positions H P
  refine ⟨⟨grid,nodeLower,C₁,cover,P,filterCap,fun q hq => (filters q hq).2.2.1.trans (le_max_right _ _),constant,crt,W',rfl,combinedWindowFilter_integral positions H P,
    combinedWindowFilter_const_ne_zero positions H P cover.positive constant,?_⟩⟩
  intro residue cell u s x A'
  have units (j : I) : 0 < u j ∧ (u j:ℝ) ≤ cU*t^ρ := by
    by_cases hj : j ∈ regular
    · have b := grid.unit j hj (residue j) (cell j)
      exact ⟨Nat.cast_pos.mp ((Real.rpow_pos_of_pos (zero_lt_one.trans gridAt.1) _).trans_le b.1),b.2.1⟩
    · have eq := grid.impulse j hj (residue j) (cell j)
      change u j = 1 at eq
      rw [eq,Nat.cast_one]
      exact ⟨Nat.one_pos,one_le_mul_of_one_le_of_one_le cU1 (Real.one_le_rpow gridAt.1.le ρp.le)⟩
  obtain ⟨wx,xcap,cut⟩ := cutoffAt.2 u (fun i => index S (a i)) le_rfl units band
  let N := x+w
  have Ccut : (N:ℝ) ≤ COut*t^(1+ρ) :=
    targetBudget a u gridAt.1 (zero_le_one.trans cU1) (by linarith [ω1,ρp]) (fun i => (units i).2)
      (fun i => (band i).2)
  have subcap : positions.card ≤ NP := card_le_univ positions
  have valuation (i : X) (u : (e (.inl i)).Tag) (hu : u ∈ (e (.inl i)).terms N) (p : S) := cBudget ((e (.inl i)).seed u) ((support N).conductor _ _ hu).2 p
  refine ⟨wx,xcap,cut,?_⟩
  apply signedGridWindow hs cover P₀ N D k₀ F A f k B NP w regular grid residue cell v
    (support N) (fun i t => (mixedTag i t).2) valuation shape degree (fun _ _ p i => order _ _)
    W (fun q hq => (fact q hq).1) (fun q hq => (fact q hq).2)
    largeDegree (fun q hq => (constant q hq).ne') filterCap subcap crt
    (fun j => (units j).1) (fun i j s bi bj => uniqueAt a i j s bi bj separated) rayRoom cut le_rfl
  intro m data n offset t' heq abs
  have absFloor : (offset.natAbs:ℝ) ≤ t^ω :=
    (by exact_mod_cast abs : (offset.natAbs:ℝ) ≤ w).trans (Nat.floor_le (by positivity))
  have ov : offset ≤ (w:ℤ) := (Int.le_natAbs (a := offset)).trans (by exact_mod_cast abs)
  have le : n ≤ N := by
    have cast : (n:ℤ) ≤ N := by dsimp [N]; linarith
    exact_mod_cast cast
  have cap (j : MixedCopy m.val) (p : S) :=
    cBudget (seedAt e t'.1 (mixedLabel m.val j)) ((support N).seedAt _ _).2 p
  have regs : Fintype.card (MixedCopy m.val) = d →
      (univ.filter fun j : MixedCopy m.val =>
        seedAt e t'.1 (mixedLabel m.val j) ≠ .impulse).card ≤ regular.card := by
    intro eq
    have rwSeed (j : MixedCopy m.val) :
        seedAt e t'.1 (mixedLabel m.val j) = label j.1 :=
      (mixedTag j.1 (chooseTag e t'.1 (mixedLabel m.val j))).1
    simp_rw [rwSeed]
    exact top.regular m eq
  exact isoAt m cover grid residue cell v (support N) data
    (fun i => ⟨(units i).1,(units i).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩)
    band separated nonzeroRay far filterCap crt (Nat.le_add_left _ _) (top.mixed m)
    offset w t' cap regs heq
    ((by exact_mod_cast le : (n:ℝ) ≤ N).trans Ccut)
    ((by exact_mod_cast le : (n:ℝ) ≤ N).trans cut) absFloor ov width

end ArticleI.Manuscript.WindowRawArrays
