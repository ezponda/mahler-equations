import WindowTaylorBudget
import WindowTupleGrid

/-! Quantitative isolation applies to the actual reindexed Taylor
terms. The arithmetic finiteness input is stated separately. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset Filter ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {m : (X ⊕ Y) →₀ ℕ} {N : ℕ}

/-- The fixed seed and smooth support of each operator tag. The
direction only constrains ray tags with nonzero scalar. -/
structure WindowTagSupports (e : ∀ j, WindowFactorExpansion (g j))
    (N : ℕ) (ray : Y → S →₀ ℕ) (F A : ℕ) where
  smooth : ∀ j t, t ∈ (e j).terms N →
    ((e j).smooth t*(e j).initial t).primeFactors ⊆ S
  conductor : ∀ j t, t ∈ (e j).terms N →
    ((e j).seed t).conductor.primeFactors ⊆ S ∧ ((e j).seed t).conductor ≤ F
  initialBound : ∀ y t, t ∈ (e (.inr y)).terms N → (e (.inr y)).initial t ≤ A
  direction : ∀ y t, t ∈ (e (.inr y)).terms N → (e (.inr y)).scalar t ≠ 0 →
    ∃ k : ℕ, (e (.inr y)).smooth t = index S (k • ray y)

theorem WindowTagSupports.dilationAt {ray : Y → S →₀ ℕ} {F A : ℕ}
    (supp : WindowTagSupports e N ray F A) (p : Outer e m N) (i : copies m) :
    (dilateAt e p i).primeFactors ⊆ S :=
  supp.smooth _ _ (chooseTag_mem e m N p i)

theorem WindowTagSupports.seedAt {ray : Y → S →₀ ℕ} {F A : ℕ}
    (supp : WindowTagSupports e N ray F A) (p : Outer e m N) (i : copies m) :
    (WindowRawArrays.seedAt e p i).conductor.primeFactors ⊆ S ∧
      (WindowRawArrays.seedAt e p i).conductor ≤ F :=
  supp.conductor _ _ (chooseTag_mem e m N p i)

/-- The slope margin and all size constants precede the common
radius. At that radius no arithmetic matching, seed budget or
separate test with a newly chosen modulus is needed. -/
theorem actualIsolationAtScale (S : Alphabet) (hs : PrimeSet S) (C η : ℝ)
    (hC : 1 < C) (hη : 0 < η) (many : 2 ≤ S.card) :
    ∃ Δ > (0:ℝ), ∀ (I : Type) [Fintype I] (G d D NP B F A : ℕ),
      0 < B → 1 ≤ A → Fintype.card I ≤ d → 0 < d →
      Fintype.card (WindowBoxTag S G I) ≤ NP →
      (∀ j : ℕ, j ≤ d+D+NP+1 → PrimitiveBandFiniteness S (Fin j)) →
      ∀ (ρ ω γ ε δ C₁ c COut : ℝ),
      0 ≤ ρ → 0 ≤ ω → 0 < γ → 0 < ε → 0 < δ → 0 < C₁ → 1 ≤ c → 0 < COut →
      (F:ℝ)*COut ≤ c → (S.card:ℝ)*δ < ρ/2 →
      ρ+δ+γ+ε < Δ → ω+γ+ε < 1 → (d:ℝ)*ρ+(D:ℝ)*(ρ+δ)+ω < γ →
      ∀ {X Y : Type} {g : X ⊕ Y → Series}
        {e : ∀ j, WindowFactorExpansion (g j)} {m : (X ⊕ Y) →₀ ℕ},
      Fintype.card (MixedCopy m)+Fintype.card (RayCopy m) ≤ D →
      ∀ᶠ L : ℝ in atTop, ∀ {a : I → S →₀ ℕ} {mesh : ℝ} {K₀ : ℕ}
        (_cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
        {P : WindowBoxTag S G I → Polynomial ℤ}
        {N f k : ℕ} {regular : Finset I}
        (grid : WindowSlotGrid S (fun j => index S (a j)) (windowBoxSize (J := G) S a L δ mesh)
          regular f F B k L ρ δ)
        (residue : I → WindowResidue f) (cell : I → Fin k)
        (v : Y → S →₀ ℕ)
        (supp : WindowTagSupports e N v F A)
        (data : ∀ p : Outer e m N, CappedOuter e p (windowBoxPositions S G a δ mesh)
          (windowSmallPositions S G a δ mesh) (windowBoxSize S a L δ mesh) P),
        let u (i : I) := grid.u i (residue i) (cell i)
        (∀ i, 0 < u i ∧ (u i:ℝ) ≤ c*L^ρ) →
        (∀ i, L ≤ (index S (a i):ℝ) ∧ (index S (a i):ℝ) ≤ C*L) →
        (∀ i j, i ≠ j →
          η ≤ ‖(fun p : S => (a i p:ℝ)/Real.log L) - (fun p : S => (a j p:ℝ)/Real.log L)‖) →
        (∀ y, v y ≠ 0) →
        (∀ i y, η ≤ ‖(fun p : S => (a i p:ℝ)/Real.log L) -
          (fun p : S => (v y p:ℝ)/(∑ s : S, Real.log (s.val:ℝ)*(v y s:ℝ)))‖) →
        (∀ q ∈ windowBoxPositions S G a δ mesh, (P q).natDegree ≤ B) →
        (∀ (p : S) q, q ∈ windowBoxPositions S G a δ mesh →
          ∀ j ∈ (P q).support, j ≠ 0 →
          let H := windowBoxSize S a L δ mesh q
          j*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(NP+1)]) →
        NP ≤ K₀ →
        Fintype.card (MixedCopy m) ≤ Fintype.card I →
        ∀ {n : ℕ} (h : ℤ) (w : ℕ) (t : ActualWord data n),
        (∀ (j : MixedCopy m) (p : S), (seedAt e t.1 (mixedLabel m j)).conductor.factorization p.val+NP ≤ K₀) →
        (Fintype.card (MixedCopy m) = Fintype.card I →
          (univ.filter fun j : MixedCopy m => seedAt e t.1 (mixedLabel m j) ≠ .impulse).card ≤ regular.card) →
        (n:ℤ) = ((∑ i, u i * index S (a i) : ℕ):ℤ) + h →
        (n:ℝ) ≤ COut*L^(1+ρ) → (n:ℝ) ≤ L^2 →
        (h.natAbs:ℝ) ≤ L^ω → h ≤ (w:ℤ) →
        (∀ q ∈ windowBoxPositions S G a δ mesh, w < windowBoxSize S a L δ mesh q) →
        (t.arithmetic a δ mesh u h).Isolated (a := a) u
          (fun j => t.occurrence a δ mesh (mixedLabel m j) (supp.dilationAt _ _) (supp.seedAt _ _).1) regular := by
  obtain ⟨Δ,dp,arithmetic⟩ := isolateWindowAtScale S hs C η hC hη
  refine ⟨Δ,dp,?_⟩
  intro I _ G d D NP B F A bp A1 dCap dpos boxes finite ρ ω γ ε δ C₁ c COut
    ρ0 ω0 γp εp δp C₁p c1 outpos cost margin sep offset mass X Y g e m counts
  let c' := (A:ℝ)*c
  have Ac : (1:ℝ) ≤ A := by exact_mod_cast A1
  have cUp : c ≤ c' := le_mul_of_one_le_left (zero_le_one.trans c1) Ac
  have c'1 : 1 ≤ c' := c1.trans cUp
  filter_upwards [arithmetic I (MixedCopy m) (RayCopy m) G d D NP B bp dCap dpos counts boxes finite
      ρ (ρ+δ) ω γ ε δ C₁ c' ρ0 (by linarith) ω0 γp εp δp c'1 sep offset mass,
    windowPowerMargin ((F:ℝ)*B*C₁) ((S.card:ℝ)*δ) (ρ/2) margin] with L isolate interior
  intro a mesh K₀ cover P N f k regular grid residue cell v supp data u units annuli separate
    rayNonzero rayDist filters crt NK md n h w t valuation regCap degree out cut hAbs hw wSmall
  let shifts := t.shiftData B NP filters crt
  let cpy (i : MixedCopy m) := t.occurrence a δ mesh (mixedLabel m i)
    (supp.dilationAt _ _) (supp.seedAt _ _).1
  have large := interior.1
  have seeds (i : copies m) := t.taylorBudget cover large ρ COut c ρ0 outpos c1 δp C₁p many F B filters i
    (supp.seedAt _ _).1 (supp.dilationAt _ _) (supp.seedAt _ _).2 cost interior.2.le out
  let initial (y : RayCopy m) := (e (.inr y.1)).initial (chooseTag e t.1 (rayLabel m y))
  have directions (y : RayCopy m) : ∃ k : ℕ,
      (e (.inr y.1)).smooth (chooseTag e t.1 (rayLabel m y)) = index S (k • v y.1) :=
    supp.direction y.1 _ (chooseTag_mem e m N t.1 (rayLabel m y)) (t.2.property (rayLabel m y))
  choose q hq using directions
  let p (y : RayCopy m) := t.2.val.seed (rayLabel m y) * initial y
  have rayEq (y : RayCopy m) :
      p y*index S (q y • v y.1) = t.2.val.seed (rayLabel m y) * dilateAt e t.1 (rayLabel m y) := by
    rw [← hq y]
    change t.2.val.seed (rayLabel m y) * initial y * _ =
      t.2.val.seed (rayLabel m y) * ((e (.inr y.1)).smooth (chooseTag e t.1 (rayLabel m y)) * initial y)
    ring
  have rays (y : RayCopy m) : v y.1 ≠ 0 ∧ 0 < p y ∧ (p y:ℝ) ≤ c'*L^(ρ+δ) := by
    refine ⟨rayNonzero y.1,?_⟩
    exact rayBudget c L (ρ+δ) A (initial y) (t.2.val.seed (rayLabel m y))
      ((e (.inr y.1)).initialPositive _) (t.occurrence a δ mesh (rayLabel m y)
        (supp.dilationAt _ _) (supp.seedAt _ _).1).positive
      (supp.initialBound y.1 _ (chooseTag_mem e m N t.1 (rayLabel m y))) (seeds _).1
  have muls (i : I) : 0 < u i ∧ (u i:ℝ) ≤ c'*L^ρ :=
    ⟨(units i).1,(units i).2.trans (mul_le_mul_of_nonneg_right cUp (by positivity))⟩
  have tCap (i : MixedCopy m) : ((cpy i).t:ℝ) ≤ c'*L^(ρ+δ) :=
    (seeds (mixedLabel m i)).1.trans (mul_le_mul_of_nonneg_right cUp (by positivity))
  let small := ⌊L^(ρ/2)⌋₊
  have tests := grid.testsForOccurrences residue cell cpy small
    (Nat.floor_le (by positivity)) (fun j => t.seed_le_cutoff _ (cpy j).positive cut)
    (fun j => (supp.seedAt _ _).2) shifts.degree shifts.bounded
  have eq : (⟨fun i => u i*index S (a i),fun j => (cpy j).degree,shifts.shift,
          fun y => p y*index S (q y • v y.1),h⟩ :
        WindowDegrees I (MixedCopy m) (WindowBoxTag S G I) (RayCopy m)) = t.arithmetic a δ mesh u h := by
    have rayFun := funext rayEq
    dsimp only [ActualWord.arithmetic]
    rw [rayFun]
    rfl
  have zero := t.signedArithmeticZero a δ mesh u h degree
  rw [← eq] at zero
  have result := isolate cover shifts u regular cpy (fun y => v y.1) p q h w small
    muls annuli separate rays (fun i y => rayDist i y.1) tCap hAbs hw wSmall zero md NK valuation
    (fun i hi => grid.impulse i hi (residue i) (cell i))
    (fun i hi p => (grid.unit i hi (residue i) (cell i)).2.2.2 p.val p.property)
    regCap (fun j h => (seeds (mixedLabel m j)).2 h)
    (fun i hi j U _ => tests.1 i hi j U) (fun i hi j U _ => tests.2 i hi j U)
  rw [eq] at result
  exact result

end ArticleI.Manuscript.WindowRawArrays
