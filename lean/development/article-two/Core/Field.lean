import Core.Descent
noncomputable section
namespace II108
open II105 II106 II107 Finset Filter
open scoped Classical NumberField
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
variable (s : Finset (Good t N α H)) (F : ∀ b : Block N, G b.1 → Germ K)

def actual (t : Data l q I G) {E : Type} [Field E] [CharZero E] (f : PowerSeries E) :=
  ∃ (i : I) (x : E × E) (g : G i) (Y : Germ E) (j r w : ℕ),
    solves t i x g Y ∧ f = theta^[j] (hassePair r w Y)
def PathEstimate (t : Data l q I G) :=
  ∀ (E : Type) [Field E] [NumberField E] (S : Finset (PowerSeries E)),
    (∀ f ∈ S, actual t f) → ∃ b c : ℕ, 1 ≤ b ∧ ∀ f ∈ S, controlled b c f

theorem finitePlain :
    (Set.range (fun u : Zone s => plain F u.val)).Finite := by
  let J := fun (z : Good t N α H) (a : Jet) =>
    theta^[a.1] (hassePair a.2.1 a.2.2 (F z.val.val.1 z.val.val.2.1))
  let S := s.biUnion fun z => (jets z).image (J z)
  refine S.finite_toSet.subset ?_
  rintro _ ⟨u,rfl⟩
  obtain ⟨z,hz,he,hj,hr,hw⟩ := u.property
  have he' := congrArg (fun w : Σ b : Block N, G b.1 => F w.1 w.2) he
  refine mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨jet u.val,?_,?_⟩⟩
  · exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hr),mem_range.mpr (Nat.lt_succ_of_le hw)⟩⟩
  · simp only [tag] at he'
    simp only [J,plain,jet,he']

def includesNodes (E : IntermediateField ℚ K) :=
  ∀ z ∈ s, z.val.val.1.2.val.1 ∈ E ∧ z.val.val.1.2.val.2 ∈ E

theorem model (hq : 2 ≤ q) (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (paths : PathEstimate t) (E : IntermediateField ℚ K) [NumberField E] (nodes : includesNodes s E) :
    ∃ (Y : Zone s → PowerSeries E) (b c : ℕ), 1 ≤ b ∧
      ∀ u, PowerSeries.map E.val.toRingHom (Y u) = plain F u.val ∧ controlled b c (Y u) := by
  let ι := E.val.toRingHom
  have lift (u : Zone s) : ∃ f : PowerSeries E, PowerSeries.map ι f = plain F u.val ∧ actual t f := by
    let B := u.val.val.1
    let g := u.val.val.2.1
    have mem : B.2.val.1 ∈ E ∧ B.2.val.2 ∈ E := by
      obtain ⟨z,hz,he,_⟩ := u.property
      have e : B = z.val.val.1 := by have ee := congrArg Sigma.fst he;exact ee
      rw [e];exact nodes z hz
    let x : E × E := (⟨_,mem.1⟩,⟨_,mem.2⟩)
    obtain ⟨f,hf,_⟩ := unique t B.1 x g hq
    have e : up ι f = F B g := (unique t B.1 B.2.val g hq).unique
      (upSolution t ι B.1 x g f hf) (sol B g)
    let a := jet u.val
    refine ⟨theta^[a.1] (hassePair a.2.1 a.2.2 f),?_,B.1,x,g,f,a.1,a.2.1,a.2.2,hf,rfl⟩
    rw [upJet,e];rfl
  choose Y eq hy using lift
  have fin : (Set.range Y).Finite := by
    apply Set.Finite.of_finite_image (f := PowerSeries.map ι) _ (PowerSeries.map_injective ι ι.injective).injOn
    rw [← Set.range_comp]
    have e : PowerSeries.map ι ∘ Y = fun u => plain F u.val := funext eq
    rw [e];exact finitePlain s F
  obtain ⟨b,c,hb,hc⟩ := paths E fin.toFinset (by
    intro f hf
    obtain ⟨u,rfl⟩ := fin.mem_toFinset.mp hf
    exact hy u)
  exact ⟨Y,b,c,hb,fun u => ⟨eq u,hc _ (fin.mem_toFinset.mpr ⟨u,rfl⟩)⟩⟩

variable [Algebra.IsAlgebraic ℚ K]
theorem fieldFor {J : Type} (P : MvPolynomial J K) :
    ∃ E : IntermediateField ℚ K, NumberField E ∧ α ∈ E ∧ includesNodes s E ∧
      ∀ m, P.coeff m ∈ E := by
  let A := insert α ((s.image fun z => z.val.val.1.2.val.1) ∪
    (s.image fun z => z.val.val.1.2.val.2) ∪ P.support.image P.coeff)
  let E := IntermediateField.adjoin ℚ (↑A : Set K)
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have sub : ∀ x ∈ A, x ∈ E := fun _ h => IntermediateField.subset_adjoin ℚ _ h
  refine ⟨E,NumberField.mk,sub _ (mem_insert_self _ _),?_,?_⟩
  · intro z hz
    exact ⟨sub _ (mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hz)))),
      sub _ (mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hz))))⟩
  · intro m
    by_cases hm : m ∈ P.support
    · exact sub _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hm)))
    · rw [MvPolynomial.notMem_support_iff.mp hm]; exact E.zero_mem
