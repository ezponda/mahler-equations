import Exact.DropPrime
import ArticleOne.I4DescensoRotationPowers
import ArticleOne.I4DescensoMarkedTransport

namespace I4Descenso
open ArticleI NumberField PowerSeries
open scoped Classical
noncomputable section

def operatorSeries : Set Series := {f | ∃ S : Alphabet, SolutionOn S f}

theorem widenSolution {S T : Alphabet} {f : Series} (incl : S ⊆ T)
    (prime : PrimeSet T) (h : SolutionOn S f) : SolutionOn T f := by
  obtain ⟨hs,zero,P,np,allowed⟩ := h
  exact ⟨prime,zero,widen incl P,widenNe incl np,
    (widenAction hs prime incl P zero).symm ▸ allowed⟩

def operatorSpace : Submodule ArticleI.K Series where
  carrier := operatorSeries
  zero_mem' := by
    have hs : PrimeSet ∅ := by simp [PrimeSet]
    exact ⟨∅,(familyIff hs _).mp ((family hs).zero_mem)⟩
  add_mem' := by
    rintro f g ⟨S,hf⟩ ⟨T,hg⟩
    have h : PrimeSet (S ∪ T) := by
      intro p hp
      rcases Finset.mem_union.mp hp with mem|mem
      · exact hf.1 p mem
      · exact hg.1 p mem
    refine ⟨S ∪ T,(familyIff h _).mp ((family h).add_mem ?_ ?_)⟩
    · exact (familyIff h _).mpr (widenSolution Finset.subset_union_left h hf)
    · exact (familyIff h _).mpr (widenSolution Finset.subset_union_right h hg)
  smul_mem' := by
    rintro c f ⟨S,hf⟩
    exact ⟨S,(familyIff hf.1 _).mp ((family hf.1).smul_mem c ((familyIff hf.1 _).mpr hf))⟩

theorem rational_eq_article : Rotation.rational ArticleI.K = ArticleI.rational := by
  ext f
  constructor
  · intro h
    obtain ⟨N,D,regular,eq⟩ := h
    exact ⟨N,D,regular,eq⟩
  · intro h
    obtain ⟨N,D,regular,eq⟩ := h
    exact ⟨N,D,regular,eq⟩

theorem solution_rescale {S : Alphabet} {f : Series} (hf : SolutionOn S f)
    (e : ℕ) (ep : 0 < e) {a : ArticleI.K} (root : a^e = 1) :
    SolutionOn S (rescale a f) := by
  apply Rotation.stableOfPrimePower {g | SolutionOn S g} ?_ e ep a root f hf
  intro p hp k b power g hg
  have bn : b ≠ 0 := by
    intro z
    rw [z,zero_pow (pow_pos hp.pos k).ne'] at power
    exact zero_ne_one power
  let u := Units.mk0 b bn
  let r : Rot p := ⟨u,⟨k,Units.ext power⟩⟩
  have eq : rootVal p r = b := rfl
  have out := rotatedSolution hp hg r
  change SolutionOn S (rescale (rootVal p r) g) at out
  rwa [eq] at out

theorem operatorSeries_rescale {f : Series} (hf : f ∈ operatorSeries)
    (e : ℕ) (ep : 0 < e) {a : ArticleI.K} (root : a^e = 1) :
    rescale a f ∈ operatorSeries := by
  obtain ⟨S,hs⟩ := hf
  exact ⟨S,solution_rescale hs e ep root⟩

theorem mapDilation (τ : ArticleI.K →+* ArticleI.K) (d : ℕ) (f : Series) :
    PowerSeries.map τ (V d f) = V d (PowerSeries.map τ f) := by
  ext n
  by_cases dv : d ∣ n <;> simp [V,PowerSeries.coeff_map,dv]

theorem mapOperator (τ : ArticleI.K ≃+* ArticleI.K) (S : Alphabet)
    (P : MvPolynomial S ArticleI.K) (f : Series) :
    PowerSeries.map τ.toRingHom (applyOp S P f) =
      applyOp S (MvPolynomial.map τ.toRingHom P) (PowerSeries.map τ.toRingHom f) := by
  unfold applyOp
  rw [MvPolynomial.support_map_of_injective P τ.injective,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [MvPolynomial.coeff_map,PowerSeries.smul_eq_C_mul,map_mul,mapDilation,
    PowerSeries.map_C,PowerSeries.smul_eq_C_mul]

theorem mapAllowedRHS (τ : ArticleI.K ≃+* ArticleI.K) {g : Series} (h : AllowedRHS g) :
    AllowedRHS (PowerSeries.map τ.toRingHom g) := by
  let _ : IsAlgClosed ArticleI.K := (IsAlgClosed.algebraicClosure_eq_bot_iff ArticleI.K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  obtain ⟨zero,N,D,⟨regular,eq⟩,roots⟩ := h
  have nonzero : D ≠ 0 := by
    intro d
    simp [d] at regular
  refine ⟨?_,N.map τ.toRingHom,D.map τ.toRingHom,⟨?_,?_⟩,?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,zero,map_zero]
  · have eval := Polynomial.eval_map_apply τ.toRingHom (p := D) (0:ArticleI.K)
    rw [map_zero] at eval
    rw [eval]
    exact (map_ne_zero τ.toRingHom).mpr regular
  · rw [Polynomial.polynomial_map_coe,Polynomial.polynomial_map_coe,← map_mul,eq]
  · exact Rotation.cyclotomicAt_map ArticleI.embed τ nonzero roots

theorem mapSolution (τ : ArticleI.K ≃+* ArticleI.K) {S : Alphabet} {f : Series}
    (h : SolutionOn S f) : SolutionOn S (PowerSeries.map τ.toRingHom f) := by
  obtain ⟨prime,zero,P,nonzero,eq⟩ := h
  refine ⟨prime,?_,MvPolynomial.map τ.toRingHom P,?_,?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,zero,map_zero]
  · exact (map_ne_zero_iff _ (MvPolynomial.map_injective τ.toRingHom τ.injective)).mpr nonzero
  · rw [← mapOperator]
    exact mapAllowedRHS τ eq

theorem mapOperatorSeries (τ : ArticleI.K ≃+* ArticleI.K) {f : Series}
    (h : f ∈ operatorSeries) : PowerSeries.map τ.toRingHom f ∈ operatorSeries := by
  obtain ⟨S,hs⟩ := h
  exact ⟨S,mapSolution τ hs⟩

/-- The rotation restricts to the classes represented by operators on some alphabet. -/
def operatorClasses : Set (Rotation.Classes ArticleI.K) :=
  Rotation.cl '' operatorSeries

theorem mem_operatorClasses_rescale {a : ArticleI.K} {e : ℕ} (ep : 0 < e)
    (root : a^e = 1) {x : Rotation.Classes ArticleI.K} (hx : x ∈ operatorClasses) :
    Rotation.rescaleClass a x ∈ operatorClasses := by
  obtain ⟨f,mem,rfl⟩ := hx
  exact ⟨rescale a f,operatorSeries_rescale mem e ep root,
    (Rotation.rescaleClass_apply a f).symm⟩

def operatorClassRotation {a : ArticleI.K} {e : ℕ} (ep : 0 < e) (root : a^e = 1) :
    operatorClasses ≃ operatorClasses where
  toFun x := ⟨Rotation.rescaleClass a x.val,mem_operatorClasses_rescale ep root x.property⟩
  invFun x := ⟨Rotation.rescaleClass a⁻¹ x.val,
    mem_operatorClasses_rescale ep (by rw [inv_pow,root,inv_one]) x.property⟩
  left_inv x := by
    have nz : a ≠ 0 := by
      intro z
      rw [z,zero_pow ep.ne'] at root
      exact zero_ne_one root
    exact Subtype.ext (Rotation.rescaleClass_leftInverse a nz x.val)
  right_inv x := by
    have nz : a ≠ 0 := by
      intro z
      rw [z,zero_pow ep.ne'] at root
      exact zero_ne_one root
    exact Subtype.ext (by
      simpa only [inv_inv] using
        Rotation.rescaleClass_leftInverse a⁻¹ (inv_ne_zero nz) x.val)

def operatorClassSpace : Submodule ArticleI.K (Rotation.Classes ArticleI.K) :=
  operatorSpace.map Rotation.cl

def operatorClassLinearRotation {a : ArticleI.K} {e : ℕ} (ep : 0 < e) (root : a^e = 1) :
    operatorClassSpace ≃ₗ[ArticleI.K] operatorClassSpace :=
  { operatorClassRotation ep root with
    map_add' := fun x y => Subtype.ext ((Rotation.rescaleClass a).map_add x.val y.val)
    map_smul' := fun c x => Subtype.ext ((Rotation.rescaleClass a).map_smul c x.val) }

theorem operatorMarkedTransport {K₀ I : Type*} [Field K₀] [NumberField K₀]
    (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ) (ι σ : ArticleI.K →+* ℂ)
    (mark : Mark.Condition (ι.comp j) α e) (contract : ‖σ (j α)‖ < 1)
    (source : Rotation.IndependenceFor (I := I) operatorSeries σ (σ (j α))) :
    Rotation.IndependenceFor (I := I) operatorSeries ι (ι (j α)) := by
  let _ : IsAlgClosed ArticleI.K := (IsAlgClosed.algebraicClosure_eq_bot_iff ArticleI.K ℂ).mp
    (algebraicClosure.algebraicClosure_eq_bot ℚ ℂ)
  exact Rotation.markedTransport j α e ι σ mark contract operatorSeries
    (fun τ _ hg => mapOperatorSeries τ hg)
    (fun a root _ hg => operatorSeries_rescale hg e mark.exponent_pos root) source

theorem operatorMarkedFromPlaces {K₀ I : Type*} [Field K₀] [NumberField K₀]
    (j : K₀ →+* ArticleI.K) (α : K₀) (e : ℕ) (ι : ArticleI.K →+* ℂ)
    (mark : Mark.Condition (ι.comp j) α e)
    (source : ∃ v : InfinitePlace K₀ ⊕ FinitePlace K₀,
      v.elim (fun w => w α < 1 ∧ ∃ σ : ArticleI.K →+* ℂ,
        σ.comp j = w.embedding ∧
        Rotation.IndependenceFor (I := I) operatorSeries σ (σ (j α)))
        (fun w => w α < 1)) :
    Rotation.IndependenceFor (I := I) operatorSeries ι (ι (j α)) := by
  obtain ⟨v,hv⟩ := source
  cases v with
  | inl v =>
    obtain ⟨contract,σ,restriction,h⟩ := hv
    have read : σ (j α) = v.embedding α := DFunLike.congr_fun restriction α
    apply operatorMarkedTransport j α e ι σ mark _ h
    rwa [read,InfinitePlace.norm_embedding_eq]
  | inr v => exact ((not_lt_of_ge (mark.finite v)) hv).elim

end
end I4Descenso
