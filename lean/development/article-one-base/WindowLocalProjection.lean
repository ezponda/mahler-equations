import WindowLocalValues
import WindowRegularProjection

/-! Local recovery on a real multiplier grid. The same functional
handles every actual input seed, including input types different
from the chosen one. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L ρ δ mesh : ℝ} {M F B k₀ : ℕ} [NeZero M]
variable {P : WindowBoxTag S G I → Polynomial ℤ}

def typeConductor (label : IntegralSeedLabel) : ℕ :=
  if label = .impulse then 0 else label.conductor

/-- At each slot the norm bound is uniform before the radius and
the grid. The two stated implications are the local inputs of the
finite conductor contraction. -/
theorem projectLocalWindowSlot (target : IntegralSeedLabel) (hf : target.conductor ∣ M)
    (tk : target.order ≤ k₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {S : Alphabet} {I : Type} [Fintype I] {G : ℕ}
      (hs : PrimeSet S) (a : I → S →₀ ℕ) {L ρ δ mesh : ℝ} {F B : ℕ}
      (P : WindowBoxTag S G I → Polynomial ℤ) (regular : Finset I) (j : I)
      (grid : WindowSlotGrid S (fun j => index S (a j)) (windowBoxSize (J := G) S a L δ mesh)
        regular M F B (k₀+1) L ρ δ)
      (large : 1 < L) (ρp : 0 ≤ ρ)
      (lower : ∀ i ∈ regular, ∀ b t, (2*((k₀+1:ℕ):ℝ)+1)*L^ρ ≤ (grid.u i b t:ℝ))
      (typeOf : j ∈ regular ↔ target ≠ .impulse)
      (fit : j ∈ regular → ∀ (l : IntegralSeedLabel)
        (d : GoodNearChoices a j P l.conductor B) r s,
        d.val.total (a j) L δ < grid.u j (WindowResidue.ofUnit r) s*index S (a j)),
      ∃ l : (ZMod M)ˣ → Fin (k₀+1) → ℂ,
        (∑ r, ∑ s, ‖l r s‖) ≤ C ∧
        ∀ (seed : IntegralSeedLabel) (T : RowRing S), seed.conductor ∣ M → seed.order ≤ k₀ →
          let read :=
            ∑ r, ∑ s, l r s * embed (localWindowValue P a L δ B regular j seed T
              (grid.u j (WindowResidue.ofUnit r) s))
          (read ≠ 0 → (target ≠ .impulse ↔ seed ≠ .impulse) ∧ typeConductor target ≤ typeConductor seed) ∧
          (typeConductor target = typeConductor seed →
            read = if seed = target then embed (MvPowerSeries.coeff (a j) T) else 0) := by
  cases target with
  | impulse =>
    refine ⟨1,zero_le_one,?_⟩
    intro S I fin G hs a L ρ δ mesh F B P regular j grid large ρp lower typeOf fit
    let l (r : (ZMod M)ˣ) (s : Fin (k₀+1)) : ℂ := if r = 1 ∧ s = 0 then 1 else 0
    have absent : j ∉ regular := fun h => typeOf.mp h rfl
    have delta (A : ℂ) : (∑ r : (ZMod M)ˣ, ∑ s : Fin (k₀+1), l r s*A) = A := by
      simp only [l,ite_mul,one_mul,zero_mul,ite_and]
      simp
    refine ⟨l,?_,?_⟩
    · simp only [l,apply_ite,norm_one,norm_zero,ite_and]
      simp
    · intro seed T divides ord read
      have value : read = if seed = .impulse then embed (MvPowerSeries.coeff (a j) T) else 0 := by
        dsimp only [read]
        by_cases eq : seed = .impulse
        · simp only [localWindowValue,if_neg absent,if_pos eq]
          exact delta _
        · simp only [localWindowValue,if_neg absent,if_neg eq,map_zero,mul_zero,sum_const_zero]
      rw [value]
      by_cases eq : seed = .impulse
      · subst seed
        simp [typeConductor]
      · simp [eq,typeConductor]
  | periodic f pos k col =>
    let : NeZero f := ⟨pos.ne'⟩
    let K : Fin (k₀+1) := ⟨k,Nat.lt_succ_of_le tk⟩
    let gap : ℝ := 1/(2*((k₀+1:ℕ):ℝ)+1)
    have gapPos : 0 < gap := by dsimp [gap]; positivity
    obtain ⟨C,c0,get⟩ := projectRegularRows (show f ∣ M from hf) col k₀ K gap gapPos
    refine ⟨C,c0,?_⟩
    intro S I fin G hs a L ρ δ mesh F B P regular j grid large ρp lower typeOf fit
    have yes : j ∈ regular := typeOf.mpr (by simp)
    let u (r : (ZMod M)ˣ) (s : Fin (k₀+1)) := grid.u j (WindowResidue.ofUnit r) s
    obtain ⟨U1,gp,box,sep,residue⟩ := grid.projectionNodes j yes large ρp (lower _ yes)
    obtain ⟨l,cost,project⟩ := get _ u U1 box sep residue
    refine ⟨l,cost,?_⟩
    intro seed T divides ord read
    cases seed with
    | impulse =>
      have zero : read = 0 := by simp [read,localWindowValue,yes]
      rw [zero]
      simp [typeConductor]
    | periodic g gpos order c =>
      let : NeZero g := ⟨gpos.ne'⟩
      let J : Fin (k₀+1) := ⟨order,Nat.lt_succ_of_le ord⟩
      let seed := IntegralSeedLabel.periodic g gpos order c
      let weight (d : GoodNearChoices a j P g B) : ℂ :=
        embed (MvPowerSeries.coeff (a j-d.val.mask) T*d.val.weights P j)
      have room (d : GoodNearChoices a j P g B) r s : d.val.correction (a j) L δ < d.val.multiplier*u r s := by
        have full := inverseWindowSlot S hs (a j) (windowPadding S L δ) (fun p => (d.val p).val)
          d.val.active g (u r s) gpos (fun p hp => ⟨(d.property p hp).1,(d.property p hp).2.1⟩)
          (fit yes seed d r s)
        exact Nat.lt_of_sub_pos full.2.1
      have readEq : read = ∑ r, ∑ s, l r s *
          ∑ d : GoodNearChoices a j P g B, weight d*component (periodicSeed g J.val ((chosenSeeds g).v c))
            (d.val.multiplier*u r s-d.val.correction (a j) L δ) := by
        simp only [read,localWindowValue,yes,if_true,reduceCtorEq,if_false,map_sum,map_mul,
          weight,component,IntegralSeedLabel.series]
        apply sum_congr rfl
        intro r _
        apply sum_congr rfl
        intro s _
        apply congrArg (fun x => l r s*x)
        apply sum_congr rfl
        intro d _
        dsimp only [u,J]
        ring
      have bound := (project hs a P L δ j B).1 (show g ∣ M from divides) ((chosenSeeds g).v c) J weight room
      have kind : typeConductor (IntegralSeedLabel.periodic f pos k col) = f := by simp [typeConductor,IntegralSeedLabel.conductor]
      have kind' : typeConductor seed = g := by simp [typeConductor,seed,IntegralSeedLabel.conductor]
      change (_ → (_ ↔ seed ≠ .impulse) ∧ _ ≤ typeConductor seed) ∧
        (_ = typeConductor seed → read = if seed = .periodic f pos k col then _ else 0)
      rw [kind,kind']
      refine ⟨fun nz => ⟨by simp [seed],bound (fun zero => nz (readEq.trans zero))⟩,?_⟩
      intro eq
      cases eq
      have h := (project hs a P L δ j B).2 c J weight room
      have weight0 : weight ⟨0,fun _ hp => ((mem_filter.mp hp).2 rfl).elim⟩ =
          embed (MvPowerSeries.coeff (a j) T) := by
        have zero : NearChoices.active (0 : NearChoices S B) = ∅ := by
          ext p
          simp [NearChoices.active]
        have mask : NearChoices.mask (0 : NearChoices S B) = 0 := by
          ext p
          change (if p ∈ (0 : NearChoices S B).active then 1 else 0) = 0
          simp [zero]
        simp only [weight,NearChoices.weights,zero,mask,tsub_zero,prod_empty,mul_one]
      have h' :
          (∑ r, ∑ s, l r s * ∑ d : GoodNearChoices a j P f B, weight d *
            component (periodicSeed f J.val ((chosenSeeds f).v c))
              (d.val.multiplier*u r s-d.val.correction (a j) L δ)) =
              if c = col ∧ J = K then embed (MvPowerSeries.coeff (a j) T) else 0 := by
        exact h.trans (if_congr Iff.rfl weight0 rfl)
      rw [readEq,h']
      have check : seed = .periodic f pos k col ↔ c = col ∧ J = K := by
        change IntegralSeedLabel.periodic f gpos order c = IntegralSeedLabel.periodic f pos k col ↔ _
        simp [Fin.ext_iff,K,J,and_comm]
      rw [check]
      by_cases good : c = col ∧ J = K <;> simp [good]

end ArticleI.Manuscript.WindowRawArrays
