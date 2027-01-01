import WindowPreparedRecovery
import WindowPreparedSamples
import WindowFactorSupports
import WindowSampleContradiction
import WindowNearBudget
import Blocks

/-! The reciprocal samples, from the actual atom and ray expansion.
Primitive minimal-sum finiteness is the only arithmetic premise of
this construction beyond the independence of the ray values. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset Filter ArticleI.LabelledCoefficients
set_option maxHeartbeats 3000000

private theorem dependentProductCost {I : Type} [Fintype I] [DecidableEq I]
    (T : I → Type) [∀ j, Fintype (T j)] (l : ∀ j, T j → ℂ) (C : ℝ)
    (bound : ∀ i, ∑ t, ‖l i t‖ ≤ C) :
    (∑ t : ∀ j, T j, ‖∏ j, l j (t j)‖) ≤ C^Fintype.card I := by
  simp_rw [norm_prod]
  rw [← Fintype.prod_sum (fun j t => ‖l j t‖)]
  simpa using prod_le_prod₀ (s:=univ) (f:=fun i => ∑ t, ‖l i t‖) (g:=fun _ => C)
    (fun _ _ => by positivity) (fun i _ => bound i)

theorem separatedSamplesOfMinimalSums
    (finite : ∀ (T : Alphabet), PrimeSet T → ∀ n : ℕ, PrimitiveBandFiniteness T (Fin n)) :
    separatedSamples := by
  intro S hs large b hb D unit X Y fx fy ne x y atom indep rays ly z values ai
  let g := Sum.elim x y
  have normalized (j : Y) : PowerSeries.constantCoeff (y j) = 0 := by
    obtain ⟨T,sol⟩ := (rays j).1
    exact sol.2.1
  obtain ⟨S',hs',sub,Q,label,R,rowExp,v,F,A,k₀,e,qu,rows,li,nrv,Fp,Ap,support,shape,order,base⟩ :=
    atomRayWindowFactors hs D unit x y atom indep normalized (fun j => (rays j).2.2)
  have size : 2 ≤ S'.card := by linarith [card_le_card sub]
  obtain ⟨T,_,sol⟩ := combinedAlphabet hs (fun j => (atomSolutionData hs unit (atom j)).1) rays
  have ai' : AlgebraicIndependent ℚ (z ∘ (Sum.inr : Y → X ⊕ Y)) := by
    let j (y : Y) : Set.range (Sum.inr : Y → X ⊕ Y) := ⟨.inr y,y,rfl⟩
    exact ai.comp j (fun _ _ h => Sum.inr.inj (congrArg Subtype.val h))
  have mixedTag (i : X) (t : (e (.inl i)).Tag) :
      (e (.inl i)).seed t = label i ∧ (e (.inl i)).initial t = 1 := by
    obtain ⟨E,h⟩ := base i
    exact ⟨(h t).1,(h t).2.1⟩
  have dictionary (i : X) : ∃ E : (e (.inl i)).Tag ≃ (S' →₀ ℕ), ∀ t,
      (e (.inl i)).initial t = 1 ∧ (e (.inl i)).smooth t = index S' (E t) ∧
        (e (.inl i)).scalar t = MvPowerSeries.coeff (E t) (R i) ∧ (e (.inl i)).seed t = label i := by
    obtain ⟨E,h⟩ := base i
    exact ⟨E,fun t => ⟨(h t).2.1,(h t).2.2.1,(h t).2.2.2,(h t).1⟩⟩
  let M := ∏ i : X, (label i).conductor
  have Mp : 0 < M := prod_pos fun i _ => (label i).conductor_pos
  let : NeZero M := ⟨Mp.ne'⟩
  have divides (i : X) : (label i).conductor ∣ M := dvd_prod_of_mem _ (mem_univ i)
  intro P₀ nonzero mixed
  obtain ⟨m₀,top⟩ := chooseRawTop label P₀ mixed
  let I := MixedCopy m₀.val
  let V (j : I) := Fin (Fintype.card {i // label i = label j.1})
  let col (j : I) : V j ≃ {i // label i = label j.1} := (Fintype.equivFin _).symm
  let U := (ZMod M)ˣ × Fin (k₀+1)
  let regular := regularCopies label m₀.val
  let deg := P₀.support.sup (fun m => (copies m).card)
  have degree (m) (hm : m ∈ P₀.support) : (copies m).card ≤ deg := le_sup (f := fun m => (copies m).card) hm
  obtain ⟨ρ,δ,mesh,ω,G,B,stride,invCost,mass,L,ρp,δp,ωp,ωm,ωδ,slope,m1,inf,band⟩ :=
    bandSignedSamples hs' size (finite S' hs') Q qu label R rowExp rows li m₀ top v
      F A k₀ deg M (k₀+1) Mp Fp Ap support nrv shape mixedTag order degree
  have labelOrder (i : X) : (label i).order ≤ k₀ := by
    obtain ⟨E,data⟩ := base i
    exact (data (E.symm 0)).1 ▸ order (.inl i) (E.symm 0)
  obtain ⟨C,c0,recover⟩ := preparedWindowRecovery hs' label R m₀ top z v divides labelOrder support shape dictionary
  obtain ⟨ks,getSample⟩ := checkedSamplesOnGrid (G := G) (I := I) (P₀ := P₀) (F := F) (A := A) (k₀ := k₀) (M := M)
    hs' Q qu label R rowExp rows sol z v support shape dictionary stride B mass m1
  let d := Fintype.card I
  let k := max ks ((invCost+1)*d+d)
  let fibres := ∑ j : I, Fintype.card (V j)
  obtain ⟨Cnat,hC⟩ := exists_nat_gt C
  refine ⟨k+1,normalizeFixedRayRecovery m₀ ai' k ?_⟩
  intro N₀
  have room := inf.eventually (windowNearShiftRoom S' hs' B δ ρ δp slope)
  obtain ⟨h,hh,fit⟩ := ((band (N₀+fibres+Cnat+1)).and room).exists
  obtain ⟨w2,threshold,L1,a,mat,matRead,matUnit,matInverse,available⟩ := hh
  let w := ⌊(L h)^ω⌋₊
  let L' := L h
  have w1 : 1 ≤ (w:ℝ) := by exact_mod_cast (show 1 ≤ w by omega)
  have cw : C ≤ (w:ℝ) := hC.le.trans (by exact_mod_cast (show Cnat ≤ w by omega))
  let grid (t : ∀ j, V j) := Classical.choice (available t)
  have roomAt (t : ∀ j, V j) (j : I) (hj : j ∈ regular)
      (l : IntegralSeedLabel) (d : GoodNearChoices (fun j => a j (t j)) j (grid t).filters l.conductor B) (b : U) :
      d.val.total (a j (t j)) L' δ <
        (grid t).grid.u j (WindowResidue.ofUnit b.1) b.2*index S' (a j (t j)) :=
    fit _ _ ((grid t).grid.unit j hj (WindowResidue.ofUnit b.1) b.2).1
      d.val.active (fun p => (d.val p).val) (fun p hp => ⟨(d.property p hp).1,Nat.le_of_lt_succ (d.val p).isLt⟩)
  obtain ⟨l,cost,recovered⟩ := recover L1 ρp.le a mat matRead matUnit grid roomAt
  let r (j : I) (t : V j) := (((mat j)⁻¹ ((col j).symm ⟨j.1,rfl⟩) t:ℚ):ℂ)
  let J := (∀ j, V j) × (I → U)
  have concrete (p : J) := getSample (grid p.1) w2 L1
    (fun j => WindowResidue.ofUnit (p.2 j).1) (fun j => (p.2 j).2)
    (fun j hj l d => roomAt p.1 j hj l d (p.2 j))
  choose a₀ ax aW aA using concrete
  let a₁ (p : J) := Grid.raise (a₀ p) w1 (le_max_left _ _ : ks ≤ k)
  let weights (p : J) :=
    (∏ j, r j (p.1 j))*((∏ j, l p.1 j (p.2 j))*Grid.undo (a₀ p))
  have nc (j : I) : ∑ t, ‖r j t‖ ≤ (w:ℝ)^(invCost+1) := by
    have entry (t : V j) : ‖r j t‖ ≤ (w:ℝ)^invCost := by
      rw [show r j t = (((mat j)⁻¹ ((col j).symm ⟨j.1,rfl⟩) t:ℚ):ℂ) from rfl,Complex.norm_ratCast]
      exact_mod_cast matInverse j _ t
    have cd : (Fintype.card (V j):ℝ) ≤ w := by
      exact_mod_cast (single_le_sum (f := fun j : I => Fintype.card (V j)) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
        (show fibres ≤ w by omega)
    have h := sum_le_sum (fun t (_ : t ∈ (univ : Finset (V j))) => entry t)
    exact h.trans (by rw [sum_const,nsmul_eq_mul,pow_succ']; exact mul_le_mul_of_nonneg_right cd (by positivity))
  have aNZ (p : J) : (a₀ p).W.coeff 0 ≠ 0 := aW p ▸ (grid p.1).W_nonzero
  refine ⟨w,by omega,J,inferInstance,a₁,weights,?_,?_⟩
  · rw [Fintype.sum_prod_type,show k = max ks ((invCost+1)*d+d) from rfl]
    refine le_trans ?_ (pow_le_pow_right₀ w1 (le_max_right _ _))
    rw [pow_add]
    refine (sum_le_sum (s := (univ : Finset (∀ j, V j)))
      (f := fun t => ∑ c : I → U, ‖weights (t,c)‖)
      (g := fun t => ‖∏ j, r j (t j)‖*(w:ℝ)^d)
      (fun t _ => ?_)).trans ?_
    · have gridCost : (∑ c : I → U, ‖∏ j, l t j (c j)‖) ≤ (w:ℝ)^d := by
        have h := Grid.cost (l t) w (fun j => (cost t j).trans cw)
        convert h using 1
        apply sum_congr (by ext; simp)
        intro _ _
        rfl
      calc
        _ ≤ ∑ c : I → U, ‖∏ j, r j (t j)‖ * ‖∏ j, l t j (c j)‖ := by
          apply sum_le_sum
          intro c _
          simp only [weights,norm_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
            (Grid.undo_le (a₀ (t,c)) (aNZ (t,c)))) (norm_nonneg _)
        _ = ‖∏ j, r j (t j)‖ * ∑ c : I → U, ‖∏ j, l t j (c j)‖ := (mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left gridCost (norm_nonneg _)
    · rw [← sum_mul, pow_mul]
      exact mul_le_mul_of_nonneg_right (dependentProductCost V r _ nc) (by positivity)
  · rw [Fintype.sum_prod_type]
    have win (p : J) : Grid.undo (a₀ p)*((a₁ p).value) = MvPolynomial.aeval z (a₀ p).A :=
      Grid.undo_mul (a₀ p) (aNZ p)
    simp only [weights,mul_assoc,win]
    simp_rw [aA,← mul_sum]
    exact recovered


/-- The arithmetic finiteness and specialization inputs used by the
reciprocal branch, with the entire signed-sample construction supplied. -/
theorem reciprocalOfMinimalSumsAndRaySpecialization
    (finite : ∀ (T : Alphabet), PrimeSet T → ∀ n : ℕ, PrimitiveBandFiniteness T (Fin n))
    (single : Roots.Single) (pure : Roots.Pure) :
    Reciprocal :=
  MixedBaseMahler.reciprocalConditional
    (Roots.rays MixedBaseMahler.twoPrimes single pure) (separatedSamplesOfMinimalSums finite)

/-- Both branches of Theorem A. The reciprocal specialization retains
the three explicit external theorem inputs of the manuscript. -/
theorem theoremAOfMinimalSumsAndRaySpecialization
    (finite : ∀ (T : Alphabet), PrimeSet T → ∀ n : ℕ, PrimitiveBandFiniteness T (Fin n))
    (single : Roots.Single) (pure : Roots.Pure) :
    TheoremA :=
  ⟨MixedBaseMahler.twoPrimes,reciprocalOfMinimalSumsAndRaySpecialization finite single pure⟩

end ArticleI.Manuscript.WindowRawArrays
