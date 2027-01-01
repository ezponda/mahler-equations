import ArticleOne.I4ContactoHouses
open ArticleI Finset Real MvPolynomial
open scoped Classical
namespace I4Contacto
noncomputable section
variable {I : Type} {S : Alphabet}

theorem fieldWeights (s : Constants) (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (sub : (s : Set K) ⊆ L) :
    ∃ (D : ℕ) (B : ℝ), 0 < D ∧ 2 ≤ B ∧ ∀ n x, Weight s n x →
      ∃ y : L, y.val = x ∧ controlled D B n y := by
  let y (i : s) : L := ⟨i.val,sub i.property⟩
  choose d hd hi using fun i => integerScale (y i)
  let D := ∏ i, d i
  obtain ⟨B,hb⟩ := (univ.image (fun a : s × (L →ₐ[ℚ] ℂ) => ‖a.2 (y a.1)‖)).exists_le
  have b : 2 ≤ max 2 B := le_max_left _ _
  refine ⟨D,max 2 B,prod_pos (fun i _ => hd i),b,fun n x h => weightLift b ?_ h⟩
  intro x hx
  let i : s := ⟨x,hx⟩
  refine ⟨y i,rfl,?_,fun σ => ?_⟩
  · obtain ⟨m,e⟩ := dvd_prod_of_mem d (mem_univ i)
    rw [pow_one,show D = d i*m from e,Nat.cast_mul,mul_comm (d i : L),mul_assoc]
    exact (isIntegral_natCast m).mul (hi i)
  · rw [pow_one]
    exact le_trans (hb _ (mem_image_of_mem _ (mem_univ (i,σ)))) (le_max_right _ _)

theorem chooseControl [Fintype I] (hs : PrimeSet S) {f : I → Series}
    (sol : ∀ i, SolutionOn S (f i)) (a : ∀ i, PrefixData S (f i)) :
    ∃ s : Constants, ∀ L : IntermediateField ℚ K, ∀ [FiniteDimensional ℚ L],
      (s : Set K) ⊆ L → ∃ ctl : CutControl hs a, ctl.L = L := by
  obtain ⟨u,k,h⟩ := familyGrowth hs sol a
  refine ⟨u,?_⟩
  intro L fin sub
  obtain ⟨D,B,p,b,ctrl⟩ := fieldWeights u L sub
  refine ⟨⟨L,fin,D,k,B,p,b,?_⟩,rfl⟩
  intro H M pm E N d s c A ca t n hn m
  let τ := sectionCut hs a H M
  let r := fun i => PowerSeries.coeff n (aeval (formalInputs f τ)
    (candidateTerm (s.ν i) (s.j i) 1))
  have w (i) : Weight u m (r i) := by
    have q := termCost (h H _ (pow_pos pm (Fintype.card S+2)))
      (smallCell (s.ν i) (s.j i) 1 (s.mem i) (L:=0) (by decide) (s.deg i)) t n hn
    rw [zero_add] at q
    exact q
  choose z eq g using fun i => ctrl _ _ (w i)
  refine ⟨∑ i, (c i:L)*((D:L)^m*z i),?_,?_,?_⟩
  · rw [splitCell,Finset.mul_sum]
    change L.val (∑ i, (c i:L)*((D:L)^m*z i)) = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,map_mul,map_pow,map_intCast,map_natCast]
    change (c i:K)*((D:K)^m*(z i).val) = (D:K)^m*((c i:K)*r i)
    rw [eq,mul_left_comm]
  · exact IsIntegral.sum _ fun i _ => (isIntegral_intCast (R:=ℤ) (c i)).mul (g i).1
  intro σ
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  have step (i) : ‖σ ((c i:L)*((D:L)^m*z i))‖ ≤ A*((D:ℝ)*B)^m := by
    rw [map_mul,map_mul,map_pow,map_natCast,map_intCast,norm_mul,norm_mul,norm_pow,
      Complex.norm_intCast,Complex.norm_natCast,mul_pow]
    exact mul_le_mul (ca i) (mul_le_mul_of_nonneg_left ((g i).2 σ) (by positivity))
      (by positivity) ((abs_nonneg _).trans (ca i))
  simpa using sum_le_sum (s:=univ) (fun i _ => step i)
